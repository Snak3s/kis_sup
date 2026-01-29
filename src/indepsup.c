#include "bitset.h"
#include "bump.h"
#include "dense.h"
#include "flags.h"
#include "import.h"
#include "inlinevector.h"
#include "internal.h"
#include "kimits.h"
#include "kitten.h"
#include "math.h"
#include "print.h"
#include "report.h"
#include "sort.h"
#include "watch.h"
#include <string.h>

#define LESS_INCIDENCE(a, b) \
  (solver->indepsup.incidence[(a)] < solver->indepsup.incidence[(b)])

#define GREATER_INCIDENCE(a, b) \
  (solver->indepsup.incidence[(a)] > solver->indepsup.incidence[(b)])

#define LESS_LIT(a, b) ((a) < (b))

#define LESS_IMPORT(a, b) \
  (solver->indepsup.import_cnt[(a)] < solver->indepsup.import_cnt[(b)])

#define GREATER_IMPORT(a, b) \
  (solver->indepsup.import_cnt[(a)] > solver->indepsup.import_cnt[(b)])

#define LUCKY_LIMIT 128
#define EXPLICIT_LIMIT 1024
#define SAMPLE_LIMIT 512

#ifdef IDX
#undef IDX
#undef LIT
#undef NOT
#endif
#define IDX(LIT) (((unsigned) (LIT)) >> 1)
#define LIT(IDX) ((IDX) << 1)
#define NOT(LIT) ((LIT) ^ 1u)

#define AND_GATE 1
#define OR_GATE 2
#define XOR_GATE 3
#define ITE_GATE 4
#define LUT_GATE 5

static void init (kissat *solver) {
  kissat_message (solver, "[is] init, %d vars", VARS);
  indepsup *is = &(solver->indepsup);
  is->solver = solver;
  is->vars = VARS;
  is->init = true;
  is->gates_cnt = 0;
  is->gates_imported = false;
  CALLOC (is->origin_indep, is->origin_vars);
  CALLOC (is->origin_mark, is->origin_lits);
  CALLOC (is->model, is->origin_vars);
  INIT_STACK (is->origin_clauses);
  INIT_STACK (is->x_clauses);
  INIT_STACK (is->gates);
  CALLOC (is->origin_occur, is->origin_lits);
  CALLOC (is->gates_as_lhs, is->origin_vars);
  CALLOC (is->gates_as_rhs, is->origin_vars);
  CALLOC (is->export_score, is->origin_vars);
  CALLOC (is->core_score, is->origin_vars);
  is->score_decay = GET_OPTION (isbumpdecay) * 1e-6;
  is->score_coef = 1.0;
  is->core_score_decay = GET_OPTION (iscorebumpdecay) * 1e-6;
  is->core_score_limit = GET_OPTION (iscorebumplimit);
  is->smp_mode = GET_OPTION (issmpmode);
  is->smp_p_neg_pol = GET_OPTION (issmppnegpol) * 1e-6;
  is->smp_p_use = GET_OPTION (issmppuse) * 1e-6;
  is->smp_ratio = GET_OPTION (issmpratio) * 1e-6;
  kissat_message (solver, "[is] init ok");
}

static void add_clause (kissat *solver, unsigned len, unsigned *clause) {
  indepsup *is = &(solver->indepsup);
  struct is_clause *c = kissat_malloc (solver, sizeof (struct is_clause) +
                                                   len * sizeof (*clause));
  c->type = 0;
  c->len = len;
  unsigned cidx = SIZE_STACK (is->origin_clauses);
  for (unsigned i = 0; i < len; i++) {
    unsigned ilit = clause[i];
    unsigned iidx = IDX (ilit);
    unsigned eidx = PEEK_STACK (solver->export, iidx);
    assert (eidx < is->origin_vars);
    unsigned elit = LIT (eidx);
    if (LIT (iidx) != ilit)
      elit = NOT (elit);
    assert (elit < is->origin_lits);
    c->lits[i] = elit;
    assert (elit < is->origin_lits);
    PUSH_STACK (is->origin_occur[elit], cidx);
  }
  PUSH_STACK (is->origin_clauses, c);
}

static void add_x_clause (kissat *solver, unsigned len, unsigned *clause) {
  indepsup *is = &(solver->indepsup);
  struct is_clause *c = kissat_malloc (solver, sizeof (struct is_clause) +
                                                   len * sizeof (*clause));
  c->type = 1;
  c->len = len;
  memcpy (c->lits, clause, len * sizeof (*clause));
  PUSH_STACK (is->x_clauses, c);
}

void kissat_indepsup_clone (kissat *solver) {
  indepsup *is = &(solver->indepsup);
  if (GET_OPTION (isclauselimit))
    if (CLAUSES > (uint64_t) (GET_OPTION (isclauselimit)))
      is->disable = true;
  if (GET_OPTION (isvarlimit))
    if (SIZE_STACK (solver->import) > (unsigned) (GET_OPTION (isvarlimit)))
      is->disable = true;
  if (!GET_OPTION (indepsup))
    is->disable = true;
  if (is->disable)
    return;
  START (indepsup);
  is->origin_vars = SIZE_STACK (solver->import);
  is->origin_lits = 2 * is->origin_vars;
  if (!is->init)
    init (solver);
  INIT_STACK (is->clause);
  for (all_clauses (c)) {
    if (c->redundant || c->garbage)
      continue;
    for (all_literals_in_clause (lit, c))
      PUSH_STACK (is->clause, lit);
    SORT_STACK (unsigned, is->clause, LESS_LIT);
    add_clause (solver, SIZE_STACK (is->clause), BEGIN_STACK (is->clause));
    CLEAR_STACK (is->clause);
  }
  for (all_literals (lit))
    for (all_binary_blocking_watches (watch, WATCHES (lit)))
      if (watch.type.binary) {
        unsigned other = watch.binary.lit;
        if (lit > other)
          continue;
        unsigned clause[2] = {lit, other};
        add_clause (solver, 2, clause);
      }
  for (unsigned i = 1; i < is->origin_vars; i++)
    is->origin_indep[i] = true;
  kissat_message (solver, "[is] %d vars, %d lits", is->origin_vars,
                  is->origin_lits);
  kissat_message (solver, "[is] %ld clauses cloned",
                  SIZE_STACK (is->origin_clauses));
  assert (SIZE_STACK (is->origin_clauses) == CLAUSES);
  is->size = is->origin_vars - 1;
  // unary clauses
  for (unsigned i = 0; i < is->origin_lits; i++)
    if (solver->values[i] == 1) {
      unsigned clause[1] = {i};
      add_clause (solver, 1, clause);
    }
  RELEASE_STACK (is->clause);
  CALLOC (is->origin_xmark, SIZE_STACK (is->origin_clauses));
  STOP (indepsup);
}

static void new_gate (kissat *solver, unsigned type, unsigned lhs,
                      unsigned arity, const unsigned *rhs) {
  assert (solver->indepsup.init);
  indepsup *is = &(solver->indepsup);
  is->gates_cnt++;
  struct is_gate *g = kissat_malloc (solver, sizeof (struct is_gate) +
                                                 arity * sizeof (*rhs));
  g->type = type;
  g->lhs = lhs;
  g->arity = arity;
  memcpy (g->rhs, rhs, arity * sizeof (*rhs));
  unsigned var = IDX (lhs);
  unsigned gidx = SIZE_STACK (is->gates);
  PUSH_STACK (is->gates, g);
  PUSH_STACK (is->gates_as_lhs[var], gidx);
  for (unsigned i = 0; i < arity; i++)
    PUSH_STACK (is->gates_as_rhs[IDX (rhs[i])], gidx);
}

static void extract_and_gates (kissat *solver) {
  indepsup *is = &(solver->indepsup);
  INIT_STACK (is->clause);
  for (unsigned i = 0; i < is->origin_lits; i++)
    is->origin_mark[i] = 0;
  unsigned gates = 0;
  unsigned tick = 0;
  for (unsigned lit = 0; lit < is->origin_lits; lit++) {
    tick++;
    unsigned nlit = NOT (lit);
    unsigned mark_cnt = 0;
    for (all_stack (unsigned, cidx, is->origin_occur[nlit])) {
      struct is_clause *c = PEEK_STACK (is->origin_clauses, cidx);
      if (c->len != 2)
        continue;
      unsigned other = c->lits[0] ^ c->lits[1] ^ nlit;
      is->origin_mark[other] = tick;
      mark_cnt++;
    }
    for (all_stack (unsigned, cidx, is->origin_occur[lit])) {
      struct is_clause *c = PEEK_STACK (is->origin_clauses, cidx);
      if (c->len <= 2)
        continue;
      if (c->len > mark_cnt + 1)
        continue;
      unsigned cnt = 0;
      for (unsigned i = 0; i < c->len; i++) {
        if (c->lits[i] == lit)
          continue;
        if (is->origin_mark[NOT (c->lits[i])] == tick) {
          cnt++;
          PUSH_STACK (is->clause, NOT (c->lits[i]));
        }
      }
      if (cnt + 1 == c->len) {
        new_gate (solver, AND_GATE, lit, cnt, BEGIN_STACK (is->clause));
        gates++;
      }
      CLEAR_STACK (is->clause);
    }
  }
  RELEASE_STACK (is->clause);
  kissat_ok (solver, "[[is]] %d and gates", gates);
}

static void extract_xor_gates (kissat *solver) {
  indepsup *is = &(solver->indepsup);
  INIT_STACK (is->clause);
  for (unsigned i = 0; i < is->origin_lits; i++)
    is->origin_mark[i] = 0;
  unsigned gates = 0;
  unsigned flag[32], flag_cidx[32];
  unsigned tick = 0;
  for (all_pointers (struct is_clause, c, is->origin_clauses)) {
    if (c->len > 5)
      continue;
    if (c->len <= 2)
      continue;
    int normal = 1;
    for (unsigned i = 0; i + 1 < c->len; i++)
      if (LIT (IDX (c->lits[i])) != c->lits[i]) {
        normal = 0;
        break;
      }
    if (!normal)
      continue;
    unsigned min_idx = IDX (c->lits[0]);
    unsigned min_occ = SIZE_STACK (is->origin_occur[LIT (min_idx)]) +
                       SIZE_STACK (is->origin_occur[NOT (LIT (min_idx))]);
    for (unsigned i = 0; i < c->len; i++) {
      unsigned occ = SIZE_STACK (is->origin_occur[LIT (i)]) +
                     SIZE_STACK (is->origin_occur[NOT (LIT (i))]);
      if (occ < min_occ) {
        min_occ = occ;
        min_idx = IDX (c->lits[i]);
      }
    }
    unsigned m = c->len;
    tick++;
    // pos lit
    for (all_stack (unsigned, cidx, is->origin_occur[LIT (min_idx)])) {
      struct is_clause *cc = PEEK_STACK (is->origin_clauses, cidx);
      if (cc->len != m)
        continue;
      int xflag = 0;
      for (unsigned i = 0; i < m; i++) {
        if (IDX (cc->lits[i]) != IDX (c->lits[i])) {
          xflag ^= (1 << m);
          break;
        }
        if (cc->lits[i] != c->lits[i])
          xflag ^= (1 << i);
      }
      if (xflag < (1 << m)) {
        flag[xflag] = tick;
        flag_cidx[xflag] = cidx;
      }
    }
    // neg lit
    for (all_stack (unsigned, cidx,
                    is->origin_occur[NOT (LIT (min_idx))])) {
      struct is_clause *cc = PEEK_STACK (is->origin_clauses, cidx);
      if (cc->len != m)
        continue;
      int xflag = 0;
      for (unsigned i = 0; i < m; i++) {
        if (IDX (cc->lits[i]) != IDX (c->lits[i])) {
          xflag ^= (1 << m);
          break;
        }
        if (cc->lits[i] != c->lits[i])
          xflag ^= (1 << i);
      }
      if (xflag < (1 << m)) {
        flag[xflag] = tick;
        flag_cidx[xflag] = cidx;
      }
    }
    // check
    int chk = 1;
    for (int i = 0; i < (1 << m); i++) {
      if (__builtin_parity (i))
        continue;
      if (flag[i] != tick) {
        chk = 0;
        break;
      }
    }
    if (chk) {
      for (unsigned i = 0; i < m; i++) {
        for (unsigned j = 0; j < m; j++)
          if (i != j)
            PUSH_STACK (is->clause, c->lits[j]);
        new_gate (solver, XOR_GATE, NOT (c->lits[i]), m - 1,
                  BEGIN_STACK (is->clause));
        CLEAR_STACK (is->clause);
        gates++;
      }
      add_x_clause (solver, m, c->lits);
      for (int i = 0; i < (1 << m); i++) {
        if (__builtin_parity (i))
          continue;
        is->origin_xmark[flag_cidx[i]] = 1;
      }
    }
  }
  for (unsigned i = 0; i < SIZE_STACK (is->origin_clauses); i++)
    if (!is->origin_xmark[i])
      PUSH_STACK (is->x_clauses, PEEK_STACK (is->origin_clauses, i));
  RELEASE_STACK (is->clause);
  kissat_message (solver, "[is] %ld xnf clauses",
                  SIZE_STACK (is->x_clauses));
  kissat_ok (solver, "[[is]] %d xor gates", gates);
}

static void extract_ite_gates (kissat *solver) {
  indepsup *is = &(solver->indepsup);
  INIT_STACK (is->clause);
  for (unsigned i = 0; i < is->origin_lits; i++)
    is->origin_mark[i] = 0;
  unsigned gates = 0;
  unsigned *condeq_pos, *condeq_neg;
  CALLOC (condeq_pos, is->origin_lits);
  CALLOC (condeq_neg, is->origin_lits);
  unsigned tick = 0;
  for (unsigned var = 1; var < is->origin_vars; var++) {
    unsigned pos = LIT (var), neg = NOT (pos);
    tick++;
    for (all_stack (unsigned, cidx, is->origin_occur[neg])) {
      if (is->origin_xmark[cidx])
        continue;
      struct is_clause *c = PEEK_STACK (is->origin_clauses, cidx);
      if (c->len == 2) {
        unsigned other = c->lits[0] ^ c->lits[1] ^ neg;
        is->origin_mark[other] = tick;
        is->origin_mark[NOT (other)] = tick;
        condeq_pos[other] = 1;
        condeq_pos[NOT (other)] = 0;
        continue;
      }
      if (c->len != 3)
        continue;
      unsigned l0 = c->lits[0], l1 = c->lits[1];
      if (l0 == neg)
        l0 = c->lits[2];
      if (l1 == neg)
        l1 = c->lits[2];
      condeq_pos[l0] = NOT (l1);
      condeq_pos[l1] = NOT (l0);
      is->origin_mark[l0] = tick;
      is->origin_mark[l1] = tick;
    }
    for (all_stack (unsigned, cidx, is->origin_occur[pos])) {
      if (is->origin_xmark[cidx])
        continue;
      struct is_clause *c = PEEK_STACK (is->origin_clauses, cidx);
      if (c->len == 2) {
        unsigned other = c->lits[0] ^ c->lits[1] ^ pos;
        if (is->origin_mark[other] == tick) {
          is->origin_mark[other]++;
          PUSH_STACK (is->clause, pos);
          if (NOT (condeq_pos[other]) == condeq_pos[NOT (other)])
            if (condeq_pos[other] > 1)
              PUSH_STACK (is->clause, condeq_pos[other]);
          new_gate (solver, LUT_GATE, other, SIZE_STACK (is->clause),
                    BEGIN_STACK (is->clause));
          CLEAR_STACK (is->clause);
          gates++;
        }
        if (is->origin_mark[NOT (other)] == tick)
          is->origin_mark[NOT (other)]++;
        condeq_neg[other] = 1;
        condeq_neg[NOT (other)] = 0;
        continue;
      }
      if (c->len != 3)
        continue;
      unsigned l0 = c->lits[0], l1 = c->lits[1];
      if (l0 == pos)
        l0 = c->lits[2];
      if (l1 == pos)
        l1 = c->lits[2];
      condeq_neg[l0] = NOT (l1);
      condeq_neg[l1] = NOT (l0);
      if (is->origin_mark[l0] == tick) {
        is->origin_mark[l0]++;
        if (NOT (condeq_neg[l0]) == condeq_neg[NOT (l0)]) {
          PUSH_STACK (is->clause, pos);
          if (NOT (condeq_pos[l0]) == condeq_pos[NOT (l0)])
            if (condeq_pos[l0] > 1)
              PUSH_STACK (is->clause, condeq_pos[l0]);
          PUSH_STACK (is->clause, condeq_neg[l0]);
          new_gate (solver,
                    SIZE_STACK (is->clause) == 3 ? ITE_GATE : LUT_GATE, l0,
                    SIZE_STACK (is->clause), BEGIN_STACK (is->clause));
          CLEAR_STACK (is->clause);
          gates++;
        }
      }
      if (is->origin_mark[l1] == tick) {
        is->origin_mark[l1]++;
        if (NOT (condeq_neg[l1]) == condeq_neg[NOT (l1)]) {
          PUSH_STACK (is->clause, pos);
          if (NOT (condeq_pos[l1]) == condeq_pos[NOT (l1)])
            if (condeq_pos[l1] > 1)
              PUSH_STACK (is->clause, condeq_pos[l1]);
          PUSH_STACK (is->clause, condeq_neg[l1]);
          new_gate (solver,
                    SIZE_STACK (is->clause) == 3 ? ITE_GATE : LUT_GATE, l1,
                    SIZE_STACK (is->clause), BEGIN_STACK (is->clause));
          CLEAR_STACK (is->clause);
          gates++;
        }
      }
    }
  }
  RELEASE_STACK (is->clause);
  DEALLOC (condeq_pos, is->origin_lits);
  DEALLOC (condeq_neg, is->origin_lits);
  kissat_ok (solver, "[[is]] %d ite gates", gates);
}

static void extract_lut_gates (kissat *solver) {
  indepsup *is = &(solver->indepsup);
  INIT_STACK (is->clause);
  for (unsigned i = 0; i < is->origin_lits; i++)
    is->origin_mark[i] = 0;
  unsigned gates = 0;
  unsigned vars[6], clauses[8];
  unsigned flag[64];
  unsigned tick = 0;
  for (unsigned var = 1; var < is->origin_vars; var++) {
    if (SIZE_STACK (is->gates_as_lhs[var]))
      continue;
    unsigned pos = LIT (var), neg = NOT (pos);
    if (SIZE_STACK (is->origin_occur[pos]) +
            SIZE_STACK (is->origin_occur[neg]) >
        8)
      continue;
    tick++;
    unsigned cur = tick;
    int fail = 0;
    memset (flag, 0, sizeof (flag));
    unsigned ccnt = 0;
    for (all_stack (unsigned, cidx, is->origin_occur[pos])) {
      struct is_clause *c = PEEK_STACK (is->origin_clauses, cidx);
      unsigned mask = 0, val = 0;
      for (unsigned i = 0; i < c->len; i++) {
        unsigned lit = c->lits[i];
        unsigned cvar = IDX (lit);
        if (cvar == var)
          continue;
        if (is->origin_mark[cvar] < cur)
          is->origin_mark[cvar] = tick++;
        unsigned idx = is->origin_mark[cvar] - cur;
        if (idx >= 6) {
          fail = 1;
          break;
        }
        vars[idx] = lit;
        mask |= 1 << idx;
        if (lit & 1)
          val |= 1 << idx;
      }
      if (fail)
        break;
      for (unsigned i = 0; i < 64; i++)
        if ((i & mask) == val)
          flag[i] |= 1 << ccnt;
      clauses[ccnt] = mask;
      ccnt++;
    }
    if (fail)
      continue;
    for (all_stack (unsigned, cidx, is->origin_occur[neg])) {
      struct is_clause *c = PEEK_STACK (is->origin_clauses, cidx);
      unsigned mask = 0, val = 0;
      for (unsigned i = 0; i < c->len; i++) {
        unsigned lit = c->lits[i];
        unsigned cvar = IDX (lit);
        if (cvar == var)
          continue;
        if (is->origin_mark[cvar] < cur)
          is->origin_mark[cvar] = tick++;
        unsigned idx = is->origin_mark[cvar] - cur;
        if (idx >= 6) {
          fail = 1;
          break;
        }
        vars[idx] = lit;
        mask |= 1 << idx;
        if (lit & 1)
          val |= 1 << idx;
      }
      if (fail)
        break;
      for (unsigned i = 0; i < 64; i++)
        if ((i & mask) == val)
          flag[i] |= 1 << ccnt;
      clauses[ccnt] = mask;
      ccnt++;
    }
    if (fail)
      continue;
    unsigned inputs = 0;
    for (int i = 1; i < (1 << ccnt); i++) {
      unsigned curvars = 0;
      for (unsigned j = 0; j < ccnt; j++)
        if (i & (1 << j))
          curvars |= clauses[j];
      if (curvars == 0)
        continue;
      if (inputs &&
          __builtin_popcount (curvars) >= __builtin_popcount (inputs))
        continue;
      int chk = 1;
      for (int j = 0; j < 64; j++)
        if ((flag[j] & i) == 0) {
          chk = 0;
          break;
        }
      if (chk) {
        if (!inputs)
          inputs = curvars;
        else if (__builtin_popcount (curvars) < __builtin_popcount (inputs))
          inputs = curvars;
      }
    }
    if (inputs) {
      for (int i = 0; i < 6; i++)
        if (inputs & (1 << i))
          PUSH_STACK (is->clause, vars[i]);
      new_gate (solver, LUT_GATE, pos, SIZE_STACK (is->clause),
                BEGIN_STACK (is->clause));
      CLEAR_STACK (is->clause);
      gates++;
    }
  }
  RELEASE_STACK (is->clause);
  kissat_ok (solver, "[[is]] %d lut gates", gates);
}

static void extract_gates (kissat *solver) {
  indepsup *is = &(solver->indepsup);
  kissat_ok (solver, "[[is]] extract gates");
  extract_and_gates (solver);
  extract_xor_gates (solver);
  extract_ite_gates (solver);
  extract_lut_gates (solver);
  is->gates_imported = true;
}

static void collect_ticks (kissat *solver) {
  indepsup *is = &(solver->indepsup);
  SET_EFFORT_LIMIT (ticks_limit, indepsup, kitten_ticks);
  is->ticks_collected += ticks_limit - solver->statistics.kitten_ticks;
  is->vars_cnt++;
  if (solver->active != is->last_vars) {
    is->vars_cnt = 0;
    is->bottleneck = false;
    is->done = false;
    is->min_ticks = 1e6;
  }
  is->last_vars = solver->active;
  if (is->vars_cnt >= 4) {
    is->bottleneck = true;
    is->min_ticks += 1e4;
  }
  kissat_message (solver, "[is] counter: %d, %c", is->vars_cnt,
                  "ny"[is->bottleneck]);
}

static void clear_gates (kissat *solver) {
  kissat_message (solver, "[is] clear gates");
  indepsup *is = &(solver->indepsup);
  is->gates_imported = false;
  for (all_pointers (struct is_gate, g, is->gates))
    kissat_free (solver, g,
                 sizeof (struct is_gate) + g->arity * sizeof (unsigned));
  for (unsigned var = 0; var < is->origin_vars; var++) {
    RELEASE_STACK (is->gates_as_lhs[var]);
    RELEASE_STACK (is->gates_as_rhs[var]);
  }
  RELEASE_STACK (is->gates);
  kissat_message (solver, "[is] clear gates ok");
}

static void clear_clauses (kissat *solver) {
  kissat_message (solver, "[is] clear clauses");
  indepsup *is = &(solver->indepsup);
  for (all_pointers (struct is_clause, c, is->x_clauses))
    if (c->type == 1)
      kissat_free (solver, c,
                   sizeof (struct is_clause) + c->len * sizeof (unsigned));
  for (all_pointers (struct is_clause, c, is->origin_clauses))
    kissat_free (solver, c,
                 sizeof (struct is_clause) + c->len * sizeof (unsigned));
  for (unsigned i = 0; i < is->origin_lits; i++)
    RELEASE_STACK (is->origin_occur[i]);
  RELEASE_STACK (is->origin_clauses);
  RELEASE_STACK (is->x_clauses);
  kissat_message (solver, "[is] clear clauses ok");
}

void kissat_indepsup_release (kissat *solver) {
  kissat_message (solver, "[is] release");
  indepsup *is = &(solver->indepsup);
  if (!is->init)
    return;
  if (is->sampling_ctick)
    DEALLOC (is->sampling_ctick, SIZE_STACK (is->x_clauses));
  DEALLOC (is->origin_xmark, SIZE_STACK (is->origin_clauses));
  clear_clauses (solver);
  clear_gates (solver);
  DEALLOC (is->origin_indep, is->origin_vars);
  DEALLOC (is->origin_mark, is->origin_lits);
  DEALLOC (is->model, is->origin_vars);
  DEALLOC (is->origin_occur, is->origin_lits);
  DEALLOC (is->gates_as_lhs, is->origin_vars);
  DEALLOC (is->gates_as_rhs, is->origin_vars);
  DEALLOC (is->export_score, is->origin_vars);
  DEALLOC (is->core_score, is->origin_vars);
  if (is->import_size)
    DEALLOC (is->import_score, is->import_size);
}

static void round_init (kissat *solver) {
  indepsup *is = &(solver->indepsup);
  kissat_message (solver, "[is] round %d init, %d vars", is->rounds, VARS);
  is->vars = VARS;
  is->init = true;
  if (!is->gates_imported)
    extract_gates (solver);
  INIT_STACK (is->worklist);
  CALLOC (is->mark, is->origin_vars);
  INIT_STACK (is->clause);
  CALLOC (is->incidence, is->origin_vars);
  solver->kitten = kitten_embedded (solver);
  kissat_message (solver, "[is] round init ok");
}

static void round_release (kissat *solver) {
  indepsup *is = &(solver->indepsup);
  kissat_message (solver, "[is] round %d release", is->rounds);
  RELEASE_STACK (is->worklist);
  DEALLOC (is->mark, is->origin_vars);
  RELEASE_STACK (is->clause);
  DEALLOC (is->incidence, is->origin_vars);
  kitten_release (solver->kitten);
  solver->kitten = 0;
  // kissat_resume_sparse_mode (solver, false, 0);
  kissat_message (solver, "[is] round release ok");
}

static void flush (kissat *solver) {
  indepsup *is = &(solver->indepsup);
  is->done = true;
  is->bottleneck = false;
  if ((uint64_t) is->ticks_limit > solver->statistics.kitten_ticks)
    is->ticks_collected = is->ticks_limit - solver->statistics.kitten_ticks;
  for (unsigned i = 0; i < is->origin_vars; i++)
    is->origin_mark[i] = 0;
  for (all_stack (unsigned, i, is->worklist))
    is->origin_mark[i] = 1;
  for (unsigned i = 0; i < is->origin_vars; i++) {
    if (!is->origin_mark[i]) {
      is->origin_indep[i] = 0;
      continue;
    }
    if ((is->origin_indep[i] & 3) != 3)
      is->done = false;
  }
}

static void prepare (kissat *solver) {
  indepsup *is = &(solver->indepsup);
  kissat_message (solver, "[is] prepare");
  // kissat_enter_dense_mode (solver, 0);
  // kissat_connect_irredundant_large_clauses (solver);
  is->rounds++;
  is->ticks_limit = is->ticks_collected + solver->statistics.kitten_ticks;
  is->ticks_collected = 0;
  for (unsigned i = 1; i < is->origin_vars; i++) {
    if (is->origin_indep[i])
      PUSH_STACK (is->worklist, i);
  }
  kissat_message (solver, "[is] prepare ok");
}

static void lucky_search (kissat *solver) {
  indepsup *is = &(solver->indepsup);
  if (!is->gates_imported)
    return;
  kissat_message (solver, "[is] lucky search, size %d", is->size);
  SORT_STACK (unsigned, is->worklist, LESS_LIT);
  int size = SIZE_STACK (is->worklist);
  unsigned *worklist = BEGIN_STACK (is->worklist);
  for (unsigned i = 0; i < is->origin_vars; i++)
    is->mark[i] = 0;
  for (int i = 0; i < size; i++)
    is->mark[worklist[i]] = 1;
  unsigned *gin_cnt;
  unsigned *queue;
  CALLOC (gin_cnt, is->gates_cnt);
  CALLOC (queue, size + 1);
  int ql = 0, qr = 0;
  for (unsigned i = 0; i < is->gates_cnt; i++)
    gin_cnt[i] = (PEEK_STACK (is->gates, i))->arity;
  unsigned ptr = 1;
  while (qr < size) {
    if (ql == qr) {
      while (is->mark[ptr] & 6)
        ptr++;
      is->mark[ptr] |= 2;
      queue[++qr] = ptr;
    }
    unsigned var = queue[++ql];
    for (all_stack (unsigned, gidx, is->gates_as_rhs[var])) {
      struct is_gate *g = PEEK_STACK (is->gates, gidx);
      unsigned lhs = IDX (g->lhs);
      if (!is->mark[lhs])
        continue;
      if (is->mark[lhs] & 6)
        continue;
      if (--gin_cnt[gidx] == 0) {
        is->mark[lhs] |= 4;
        queue[++qr] = lhs;
      }
    }
  }
  DEALLOC (queue, size + 1);
  DEALLOC (gin_cnt, is->gates_cnt);
  int cnt = 0;
  for (int i = 0; i < size; i++) {
    unsigned idx = worklist[i];
    if (is->mark[idx] & 4)
      continue;
    cnt++;
  }
  if (cnt <= LUCKY_LIMIT) {
    kissat_message (solver, "[is] lucky size %d", cnt);
    cnt = 0;
    for (int i = 0; i < size; i++) {
      unsigned idx = worklist[i];
      if (is->mark[idx] & 4)
        continue;
      worklist[cnt++] = idx;
    }
    is->size = cnt;
    RESIZE_STACK (is->worklist, cnt);
  } else {
    kissat_message (solver, "[is] lucky size %d, ignored", cnt);
  }
}

static void explicit_search (kissat *solver) {
  indepsup *is = &(solver->indepsup);
  if (!is->gates_imported)
    return;
  if (is->size < EXPLICIT_LIMIT)
    return;
  kissat_message (solver, "[is] explicit search, size %d", is->size);
  for (unsigned i = 0; i < is->origin_vars; i++)
    is->incidence[i] =
        SIZE_STACK (is->gates_as_rhs[i]) + SIZE_STACK (is->gates_as_lhs[i]);
  SORT_STACK (unsigned, is->worklist, LESS_INCIDENCE);
  int size = SIZE_STACK (is->worklist);
  unsigned *worklist = BEGIN_STACK (is->worklist);
  for (unsigned i = 0; i < is->origin_vars; i++)
    is->mark[i] = 0;
  for (int i = 0; i < size; i++)
    is->mark[worklist[i]] = 1;
  // bfs from roots, mark all vars can be inferred from roots
  unsigned *gin_cnt;
  unsigned *queue;
  CALLOC (gin_cnt, is->gates_cnt);
  CALLOC (queue, size + 1);
  int qr = 0;
  for (unsigned i = 0; i < is->gates_cnt; i++)
    gin_cnt[i] = (PEEK_STACK (is->gates, i))->arity;
  for (unsigned i = 0; i < is->origin_vars; i++) {
    if (!is->mark[i])
      continue;
    if (SIZE_STACK (is->gates_as_lhs[i]) == 0) {
      is->mark[i] |= 2;
      queue[qr++] = i;
    }
  }
  while (qr > 0) {
    unsigned var = queue[--qr];
    for (all_stack (unsigned, gidx, is->gates_as_rhs[var])) {
      struct is_gate *g = PEEK_STACK (is->gates, gidx);
      unsigned lhs = IDX (g->lhs);
      if (!is->mark[lhs])
        continue;
      if (is->mark[lhs] & 4)
        continue;
      if (--gin_cnt[gidx] == 0) {
        is->mark[lhs] |= 4;
        queue[++qr] = lhs;
      }
    }
  }
  DEALLOC (queue, size + 1);
  DEALLOC (gin_cnt, is->gates_cnt);
  // greedy ind search
  int cnt = 0;
  for (int i = 0; i < size; i++) {
    unsigned idx = worklist[i];
    for (all_stack (unsigned, gidx, is->gates_as_lhs[idx])) {
      struct is_gate *g = PEEK_STACK (is->gates, gidx);
      bool ok = true;
      int arity = g->arity;
      for (int j = 0; j < arity; j++) {
        unsigned lit = g->rhs[j];
        if (!is->mark[IDX (lit)]) {
          ok = false;
          break;
        }
      }
      if (ok) {
        is->mark[idx] = 0;
        break;
      }
    }
    if (!is->mark[idx])
      continue;
    if (is->mark[idx] & 4)
      continue;
    worklist[cnt++] = idx;
  }
  RESIZE_STACK (is->worklist, cnt);
  is->size = cnt;
  kissat_message (solver, "[is] explicit search end, size %d", is->size);
}

static void prepare_kitten_clauses (kissat *solver) {
  kissat_message (solver, "[is] kitten clauses");
  kitten *kitten = solver->kitten;
  indepsup *is = &(solver->indepsup);
  kitten_clear (kitten);
  for (all_pointers (struct is_clause, c, is->origin_clauses)) {
    assert (SIZE_STACK (is->clause) == 0);
    for (unsigned i = 0; i < c->len; i++)
      PUSH_STACK (is->clause, c->lits[i]);
    kitten_clause (kitten, SIZE_STACK (is->clause),
                   BEGIN_STACK (is->clause));
    CLEAR_STACK (is->clause);
    for (unsigned i = 0; i < c->len; i++)
      PUSH_STACK (is->clause, c->lits[i] + is->origin_lits);
    kitten_clause (kitten, SIZE_STACK (is->clause),
                   BEGIN_STACK (is->clause));
    CLEAR_STACK (is->clause);
  }
  for (all_stack (unsigned, idx, is->worklist)) {
    unsigned lit = LIT (idx);
    {
      unsigned clause[3] = {
          NOT (lit) + is->origin_lits + is->origin_lits, // not z[i]
          NOT (lit),                                     // not x[i]
          lit + is->origin_lits                          // y[i]
      };
      kitten_clause (kitten, 3, clause);
    }
    {
      unsigned clause[3] = {
          NOT (lit) + is->origin_lits + is->origin_lits, // not z[i]
          NOT (lit) + is->origin_lits,                   // not y[i]
          lit                                            // x[i]
      };
      kitten_clause (kitten, 3, clause);
    }
  }
  kitten_track_antecedents (kitten);
  kissat_message (solver, "[is] kitten clauses ok");
}

static void traverse (void *ptr, bool learned, size_t len,
                      const unsigned int *lits) {
  kissat *solver = (kissat *) ptr;
  indepsup *is = &(solver->indepsup);
  (void) learned;
  for (size_t i = 0; i < len; i++) {
    if (lits[i] >= 2 * is->origin_lits)
      continue;
    int var = IDX (lits[i] % is->origin_lits);
    is->core_score[var] += 1.0;
  }
}

static int call_kitten (kissat *solver, unsigned var) {
  kitten *kitten = solver->kitten;
  indepsup *is = &(solver->indepsup);
  int64_t remain_ticks = is->ticks_limit - solver->statistics.kitten_ticks;
  if (remain_ticks < 0)
    return -1;
  remain_ticks = is->min_ticks;
  unsigned vis = is->origin_indep[var] >> 2;
  remain_ticks = 16 * remain_ticks / (15 - vis);
  kitten_randomize_phases (kitten);
  kitten_set_ticks_limit (kitten, remain_ticks);
  int res = kitten_solve (kitten);
  kissat_message (solver,
                  "[is] @kitten test var %d in %ld ticks, result %d", var,
                  remain_ticks, res);
  if (res == 20 && GET_OPTION (indepsupcorebump)) {
    uint64_t learned = 0;
    kitten_compute_clausal_core (kitten, &learned);
    kitten_traverse_core_clauses (kitten, solver, traverse);
  }
  return res;
}

static void implicit_search (kissat *solver) {
  kitten *kitten = solver->kitten;
  indepsup *is = &(solver->indepsup);
  kissat_message (solver, "[is] implicit search, size %d", is->size);
  for (unsigned i = 0; i < is->origin_vars; i++) {
    unsigned pos_inc = SIZE_STACK (is->origin_occur[LIT (i)]);
    unsigned neg_inc = SIZE_STACK (is->origin_occur[NOT (LIT (i))]);
    is->incidence[i] = MIN (pos_inc, neg_inc);
    is->incidence[i] <<= 4;
    is->incidence[i] += 15 - (is->origin_indep[i] >> 2);
  }
  SORT_STACK (unsigned, is->worklist, LESS_INCIDENCE);
  prepare_kitten_clauses (solver);
  // simple search
  unsigned *worklist = BEGIN_STACK (is->worklist);
  int size = SIZE_STACK (is->worklist);
  int ptr = 0;
  for (int i = 0; i < size; i++) {
    unsigned idx = worklist[i];
    if (is->origin_indep[idx] & 2) {
      worklist[ptr++] = idx;
      continue;
    }
    // not unknown
    unsigned lit = LIT (idx);
    for (int j = 0; j < ptr; j++)
      kitten_assume (kitten,
                     LIT (worklist[j]) + is->origin_lits + is->origin_lits);
    for (int j = i + 1; j < size; j++)
      kitten_assume (kitten,
                     LIT (worklist[j]) + is->origin_lits + is->origin_lits);
    kitten_assume (kitten, lit);
    kitten_assume (kitten, NOT (lit) + is->origin_lits);
    int res = call_kitten (solver, idx);
    if (res != 20 && res != 0)
      worklist[ptr++] = idx;
    // mark in set I
    if (res == 10)
      is->origin_indep[idx] |= 2;
    if (res == 0) {
      unsigned vis = is->origin_indep[idx] >> 2;
      vis++;
      if (vis >= 15)
        is->origin_indep[idx] |= 2;
      is->origin_indep[idx] &= 3;
      is->origin_indep[idx] |= vis << 2;
      i--;
    }
  }
  RESIZE_STACK (is->worklist, ptr);
  is->size = ptr;
  kissat_message (solver, "[is] implicit search end, size %d", is->size);
}

static int fast_call_kitten (kissat *solver, unsigned var) {
  kitten *kitten = solver->kitten;
  indepsup *is = &(solver->indepsup);
  int64_t remain_ticks = is->min_ticks;
  kitten_randomize_phases (kitten);
  kitten_set_ticks_limit (kitten, remain_ticks);
  int res = kitten_solve (kitten);
  kissat_message (solver,
                  "[is] @kitten test var %d in %ld ticks, result %d", var,
                  remain_ticks, res);
  return res;
}

static void fast_implicit_search (kissat *solver) {
  kitten *kitten = solver->kitten;
  indepsup *is = &(solver->indepsup);
  kissat_message (solver, "[is] fast implicit search, size %d", is->size);
  for (unsigned i = 0; i < is->origin_vars; i++) {
    unsigned pos_inc = SIZE_STACK (is->origin_occur[LIT (i)]);
    unsigned neg_inc = SIZE_STACK (is->origin_occur[NOT (LIT (i))]);
    is->incidence[i] = MIN (pos_inc, neg_inc);
    is->incidence[i] <<= 4;
    is->incidence[i] += 15 - (is->origin_indep[i] >> 2);
  }
  SORT_STACK (unsigned, is->worklist, LESS_INCIDENCE);
  prepare_kitten_clauses (solver);
  // simple search
  unsigned *worklist = BEGIN_STACK (is->worklist);
  int size = SIZE_STACK (is->worklist);
  int ptr = 0;
  for (int i = 0; i < size; i++) {
    unsigned idx = worklist[i];
    if (is->origin_indep[idx] & 2) {
      worklist[ptr++] = idx;
      continue;
    }
    // not unknown
    unsigned lit = LIT (idx);
    for (int j = 0; j < ptr; j++)
      kitten_assume (kitten,
                     LIT (worklist[j]) + is->origin_lits + is->origin_lits);
    for (int j = i + 1; j < size; j++)
      kitten_assume (kitten,
                     LIT (worklist[j]) + is->origin_lits + is->origin_lits);
    kitten_assume (kitten, lit);
    kitten_assume (kitten, NOT (lit) + is->origin_lits);
    int res = fast_call_kitten (solver, idx);
    if (res != 20 && res != 0)
      worklist[ptr++] = idx;
    // mark in set I
    if (res == 10)
      is->origin_indep[idx] |= 2;
    if (res == 0) {
      unsigned vis = 15;
      is->origin_indep[idx] |= 2;
      is->origin_indep[idx] &= 3;
      is->origin_indep[idx] |= vis << 2;
      i--;
    }
  }
  RESIZE_STACK (is->worklist, ptr);
  is->size = ptr;
  kissat_message (solver, "[is] fast implicit search end, size %d",
                  is->size);
}

#define FILL 0xffffffffffffffffull
#define FILL1 0x5555555555555555ull
#define FILL2 0x3333333333333333ull
#define FILL4 0x0f0f0f0f0f0f0f0full
#define FILL8 0x00ff00ff00ff00ffull
#define FILL16 0x0000ffff0000ffffull
#define FILL32 0x00000000ffffffffull

// for testing
static void propagate_single (kissat *solver) {
  indepsup *is = &(solver->indepsup);
  kissat_ok (solver, "[[is]] start propagation");
  unsigned nlits = is->origin_lits;
  unsigned nclauses = SIZE_STACK (is->x_clauses);
  uint64_t *pos;
  unsigned *ctick;
  unsigned *queue;
  CALLOC (pos, nlits);
  CALLOC (ctick, nclauses);
  CALLOC (queue, nclauses);
  uint64_t bound = (1llu << is->size);
  unsigned *indep = BEGIN_STACK (is->worklist);
  kissat_message (solver, "I: size %u", is->size);
  for (unsigned i = 0; i < is->size; i++)
    kissat_message (solver, " > %u", indep[i]);
  for (unsigned i = 0; i < nclauses; i++)
    ctick[i] = nclauses - i - 1;
  struct is_clause **clauses = BEGIN_STACK (is->x_clauses);
  uint64_t tot_prop = 0, fail_prop = 0;
  for (uint64_t init = 0; init < bound; init++) {
    memset (pos, 0, sizeof (uint64_t) * nlits);
    for (unsigned i = 0; i < is->size; i++)
      if ((init >> i) & 1)
        pos[LIT (indep[i])] = FILL;
      else
        pos[NOT (LIT (indep[i]))] = FILL;
    for (unsigned i = 0; i < nclauses; i++)
      queue[ctick[i]] = i;
    unsigned ql = 0, qr = 0, qcnt = nclauses;
    uint64_t prop_unsat = 0;
    unsigned tick = 0;
    unsigned assign_counter = 0;
    while (qcnt > 0 && prop_unsat != FILL && assign_counter <= nclauses) {
      tot_prop++;
      unsigned cidx = queue[ql];
      struct is_clause *c = clauses[cidx];
      if (++ql >= nclauses)
        ql = 0;
      qcnt--;
      uint64_t unassign = 0;
      uint64_t invalid = 0;
      if (c->type == 0) {
        // normal clause
        uint64_t sat = 0;
        uint64_t unsat = FILL;
        for (unsigned i = 0; i < c->len; i++) {
          unsigned lit = c->lits[i];
          sat |= pos[lit];
          unsat &= pos[NOT (lit)];
          uint64_t cur = pos[lit] | pos[NOT (lit)];
          invalid |= unassign & (cur ^ FILL);
          unassign |= cur ^ FILL;
        }
        invalid &= FILL ^ sat;
        prop_unsat |= unsat;
        uint64_t assign = (FILL ^ sat) & (FILL ^ invalid) & unassign;
        if (assign) {
          assign_counter = 0;
          for (unsigned i = 0; i < c->len; i++) {
            unsigned lit = c->lits[i];
            uint64_t cur = pos[lit] | pos[NOT (lit)];
            uint64_t mask = (cur ^ FILL) & assign;
            pos[lit] |= mask;
          }
        } else
          assign_counter++;
      } else {
        // xor clause
        uint64_t x = 0;
        for (unsigned i = 0; i < c->len; i++) {
          unsigned lit = c->lits[i];
          x ^= pos[lit];
          uint64_t cur = pos[lit] | pos[NOT (lit)];
          invalid |= unassign & (cur ^ FILL);
          unassign |= cur ^ FILL;
        }
        uint64_t unsat = (x ^ FILL) & (unassign ^ FILL);
        prop_unsat |= unsat;
        uint64_t assign = (FILL ^ invalid) & unassign;
        if (assign) {
          assign_counter = 0;
          for (unsigned i = 0; i < c->len; i++) {
            unsigned lit = c->lits[i];
            uint64_t cur = pos[lit] | pos[NOT (lit)];
            uint64_t mask = (cur ^ FILL) & assign;
            pos[lit] |= (x ^ FILL) & mask;
            pos[NOT (lit)] |= x & mask;
          }
        } else
          assign_counter++;
      }
      if (invalid) {
        queue[qr] = cidx;
        if (++qr >= nclauses)
          qr = 0;
        qcnt++;
        fail_prop++;
        continue;
      }
      ctick[cidx] = tick++;
    }
    if (assign_counter > nclauses) {
      kissat_ok (solver, "[[is]] cannot assign, disabled");
      is->disable = true;
      DEALLOC (pos, nlits);
      DEALLOC (ctick, nclauses);
      DEALLOC (queue, nclauses);
      return;
    }
    while (qcnt > 0) {
      unsigned cidx = queue[ql];
      ql = (ql + 1) % nclauses;
      qcnt--;
      ctick[cidx] = tick++;
    }
    if (prop_unsat == FILL) {
      if ((init & 0xffff) == 0xffff) {
        kissat_message (
            solver, "[is] @%08lx unsat, avg %.2f props, fail %.2f%%", init,
            tot_prop * 1.0 / init, fail_prop * 100.0 / tot_prop);
        REPORT (0, 'I');
      }
      continue;
    }
    kissat_ok (solver, "[[is]] sat");
    int64_t mask = FILL ^ prop_unsat;
    mask = 1ull << __builtin_ctzll (mask);
    for (unsigned i = 1; i < is->origin_vars; i++)
      if (pos[LIT (i)] & mask)
        is->model[i] = 1;
      else
        is->model[i] = -1;
    is->res = 10;
    DEALLOC (pos, nlits);
    DEALLOC (ctick, nclauses);
    DEALLOC (queue, nclauses);
    return;
  }
  kissat_ok (solver, "[[is]] unsat");
  DEALLOC (pos, nlits);
  DEALLOC (ctick, nclauses);
  DEALLOC (queue, nclauses);
  is->res = 20;
  solver->inconsistent = true;
}

static void propagate (kissat *solver) {
  indepsup *is = &(solver->indepsup);
  kissat_ok (solver, "[[is]] start propagation");
  unsigned nlits = is->origin_lits;
  unsigned nclauses = SIZE_STACK (is->x_clauses);
  uint64_t *pos;
  unsigned *ctick;
  unsigned *queue;
  CALLOC (pos, nlits);
  CALLOC (ctick, nclauses);
  CALLOC (queue, nclauses);
  uint64_t bound = (1llu << is->size) / 64;
  unsigned *indep = BEGIN_STACK (is->worklist);
  kissat_message (solver, "I: size %u", is->size);
  for (unsigned i = 0; i < is->size; i++)
    kissat_message (solver, " > %u", indep[i]);
  for (unsigned i = 0; i < nclauses; i++)
    ctick[i] = nclauses - i - 1;
  struct is_clause **clauses = BEGIN_STACK (is->x_clauses);
  uint64_t tot_prop = 0, fail_prop = 0;
  for (uint64_t init = 0; init < bound; init++) {
    memset (pos, 0, sizeof (uint64_t) * nlits);
    for (unsigned i = 6; i < is->size; i++)
      if ((init >> (i - 6)) & 1)
        pos[LIT (indep[i])] = FILL;
      else
        pos[NOT (LIT (indep[i]))] = FILL;
    switch (MIN (is->size, 5)) {
    case 5:
      pos[LIT (indep[5])] = FILL32;
      pos[NOT (LIT (indep[5]))] = FILL ^ FILL32;
      __attribute__ ((fallthrough));
    case 4:
      pos[LIT (indep[4])] = FILL16;
      pos[NOT (LIT (indep[4]))] = FILL ^ FILL16;
      __attribute__ ((fallthrough));
    case 3:
      pos[LIT (indep[3])] = FILL8;
      pos[NOT (LIT (indep[3]))] = FILL ^ FILL8;
      __attribute__ ((fallthrough));
    case 2:
      pos[LIT (indep[2])] = FILL4;
      pos[NOT (LIT (indep[2]))] = FILL ^ FILL4;
      __attribute__ ((fallthrough));
    case 1:
      pos[LIT (indep[1])] = FILL2;
      pos[NOT (LIT (indep[1]))] = FILL ^ FILL2;
      __attribute__ ((fallthrough));
    case 0:
      pos[LIT (indep[0])] = FILL1;
      pos[NOT (LIT (indep[0]))] = FILL ^ FILL1;
      break;
    }
    for (unsigned i = 0; i < nclauses; i++)
      queue[ctick[i]] = i;
    unsigned ql = 0, qr = 0, qcnt = nclauses;
    uint64_t prop_unsat = 0;
    unsigned tick = 0;
    unsigned assign_counter = 0;
    while (qcnt > 0 && prop_unsat != FILL && assign_counter <= nclauses) {
      tot_prop++;
      unsigned cidx = queue[ql];
      struct is_clause *c = clauses[cidx];
      if (++ql >= nclauses)
        ql = 0;
      qcnt--;
      uint64_t unassign = 0;
      uint64_t invalid = 0;
      if (c->type == 0) {
        // normal clause
        uint64_t sat = 0;
        uint64_t unsat = FILL;
        for (unsigned i = 0; i < c->len; i++) {
          unsigned lit = c->lits[i];
          sat |= pos[lit];
          unsat &= pos[NOT (lit)];
          uint64_t cur = pos[lit] | pos[NOT (lit)];
          invalid |= unassign & (cur ^ FILL);
          unassign |= cur ^ FILL;
        }
        invalid &= FILL ^ sat;
        prop_unsat |= unsat;
        uint64_t assign = (FILL ^ sat) & (FILL ^ invalid) & unassign;
        if (assign) {
          assign_counter = 0;
          for (unsigned i = 0; i < c->len; i++) {
            unsigned lit = c->lits[i];
            uint64_t cur = pos[lit] | pos[NOT (lit)];
            uint64_t mask = (cur ^ FILL) & assign;
            pos[lit] |= mask;
          }
        } else
          assign_counter++;
      } else {
        // xor clause
        uint64_t x = 0;
        for (unsigned i = 0; i < c->len; i++) {
          unsigned lit = c->lits[i];
          x ^= pos[lit];
          uint64_t cur = pos[lit] | pos[NOT (lit)];
          invalid |= unassign & (cur ^ FILL);
          unassign |= cur ^ FILL;
        }
        uint64_t unsat = (x ^ FILL) & (unassign ^ FILL);
        prop_unsat |= unsat;
        uint64_t assign = (FILL ^ invalid) & unassign;
        if (assign) {
          assign_counter = 0;
          for (unsigned i = 0; i < c->len; i++) {
            unsigned lit = c->lits[i];
            uint64_t cur = pos[lit] | pos[NOT (lit)];
            uint64_t mask = (cur ^ FILL) & assign;
            pos[lit] |= (x ^ FILL) & mask;
            pos[NOT (lit)] |= x & mask;
          }
        } else
          assign_counter++;
      }
      if (invalid) {
        queue[qr] = cidx;
        if (++qr >= nclauses)
          qr = 0;
        qcnt++;
        fail_prop++;
        continue;
      }
      ctick[cidx] = tick++;
    }
    if (assign_counter > nclauses) {
      kissat_ok (solver, "[[is]] cannot assign, disabled");
      is->disable = true;
      DEALLOC (pos, nlits);
      DEALLOC (ctick, nclauses);
      DEALLOC (queue, nclauses);
      return;
    }
    while (qcnt > 0) {
      unsigned cidx = queue[ql];
      ql = (ql + 1) % nclauses;
      qcnt--;
      ctick[cidx] = tick++;
    }
    if (prop_unsat == FILL) {
      if ((init & 0x3fff) == 0x3fff) {
        kissat_message (solver,
                        "[is] @%08lx unsat, avg %.2f props, fail %.2f%%",
                        (init << 6) | 0x3f, tot_prop * 1.0 / init,
                        fail_prop * 100.0 / tot_prop);
        REPORT (0, 'I');
      }
      continue;
    }
    kissat_ok (solver, "[[is]] sat");
    int64_t mask = FILL ^ prop_unsat;
    mask = 1ull << __builtin_ctzll (mask);
    for (unsigned i = 1; i < is->origin_vars; i++)
      if (pos[LIT (i)] & mask)
        is->model[i] = 1;
      else
        is->model[i] = -1;
    is->res = 10;
    DEALLOC (pos, nlits);
    DEALLOC (ctick, nclauses);
    DEALLOC (queue, nclauses);
    return;
  }
  kissat_ok (solver, "[[is]] unsat");
  DEALLOC (pos, nlits);
  DEALLOC (ctick, nclauses);
  DEALLOC (queue, nclauses);
  is->res = 20;
  solver->inconsistent = true;
}

static void propagate_bitset (kissat *solver) {
  indepsup *is = &(solver->indepsup);
  kissat_ok (solver, "[[is]] start bitset propagation");
  unsigned nlits = is->origin_lits;
  unsigned nclauses = SIZE_STACK (is->x_clauses);
  bitset *pos;
  unsigned *ctick;
  unsigned *queue;
  CALLOC (pos, nlits);
  CALLOC (ctick, nclauses);
  CALLOC (queue, nclauses);
  for (unsigned i = 0; i < nlits; i++)
    bitset_alloc (pos[i]);
  assert (is->size >= BITSET_BITS);
  uint64_t bound = (1llu << (is->size - BITSET_BITS));
  unsigned *indep = BEGIN_STACK (is->worklist);
  kissat_message (solver, "I: size %u", is->size);
  for (unsigned i = 0; i < is->size; i++)
    kissat_message (solver, " > %u", indep[i]);
  for (unsigned i = 0; i < nclauses; i++)
    ctick[i] = nclauses - i - 1;
  struct is_clause **clauses = BEGIN_STACK (is->x_clauses);
  uint64_t tot_prop = 0, fail_prop = 0;
  bitset prop_unsat;
  bitset assign, unassign, invalid, sat, unsat, x;
  bitset_alloc (prop_unsat);
  bitset_alloc (assign);
  bitset_alloc (unassign);
  bitset_alloc (invalid);
  bitset_alloc (sat);
  bitset_alloc (unsat);
  bitset_alloc (x);
  for (uint64_t init = 0; init < bound; init++) {
    for (unsigned i = 0; i < nlits; i++)
      bitset_clear (pos[i]);
    for (unsigned i = BITSET_BITS; i < is->size; i++)
      if ((init >> (i - BITSET_BITS)) & 1)
        bitset_fill (pos[LIT (indep[i])]);
      else
        bitset_fill (pos[NOT (LIT (indep[i]))]);
    for (int i = 0; i < BITSET_BITS; i++) {
      bitset vpos = pos[LIT (indep[i])];
      bitset vneg = pos[NOT (LIT (indep[i]))];
      bitset_fill_period (vpos, i);
      bitset_wrapper_begin (vpos, vneg) { *vneg_it = ~(*vpos_it); }
      bitset_wrapper_end ();
    }
    for (unsigned i = 0; i < nclauses; i++)
      queue[ctick[i]] = i;
    unsigned ql = 0, qr = 0, qcnt = nclauses;
    bitset_clear (prop_unsat);
    unsigned tick = 0;
    uint64_t prop_unsat_sum = 0;
    unsigned assign_counter = 0;
    while (qcnt > 0 && prop_unsat_sum != FILL &&
           assign_counter <= nclauses) {
      prop_unsat_sum = FILL;
      tot_prop++;
      unsigned cidx = queue[ql];
      struct is_clause *c = clauses[cidx];
      if (++ql >= nclauses)
        ql = 0;
      qcnt--;
      bitset_clear (unassign);
      bitset_clear (invalid);
      uint64_t invalid_sum = 0;
      if (c->type == 0) {
        // normal clause
        bitset_clear (sat);
        bitset_fill (unsat);
        for (unsigned i = 0; i < c->len; i++) {
          unsigned lit = c->lits[i];
          bitset vpos = pos[lit], vneg = pos[NOT (lit)];
          bitset_wrapper_begin (sat, unsat, invalid, unassign, vpos, vneg) {
            *sat_it |= *vpos_it;
            *unsat_it &= *vneg_it;
            uint64_t cur = *vpos_it | *vneg_it;
            *invalid_it |= *unassign_it & (~cur);
            *unassign_it |= ~cur;
          }
          bitset_wrapper_end ();
        }
        uint64_t assign_sum = 0;
        bitset_wrapper_begin (prop_unsat, invalid, sat, unsat, assign,
                              unassign) {
          *invalid_it &= ~(*sat_it);
          *prop_unsat_it |= *unsat_it;
          *assign_it = (~(*sat_it)) & (~(*invalid_it)) & *unassign_it;
          assign_sum |= *assign_it;
          prop_unsat_sum &= *prop_unsat_it;
          invalid_sum |= *invalid_it;
        }
        bitset_wrapper_end ();
        if (assign_sum) {
          assign_counter = 0;
          for (unsigned i = 0; i < c->len; i++) {
            unsigned lit = c->lits[i];
            bitset vpos = pos[lit], vneg = pos[NOT (lit)];
            bitset_wrapper_begin (vpos, vneg, assign) {
              uint64_t cur = *vpos_it | *vneg_it;
              uint64_t mask = (~cur) & *assign_it;
              *vpos_it |= mask;
            }
            bitset_wrapper_end ();
          }
        } else
          assign_counter++;
      } else {
        // xor clause
        bitset_clear (x);
        for (unsigned i = 0; i < c->len; i++) {
          unsigned lit = c->lits[i];
          bitset vpos = pos[lit], vneg = pos[NOT (lit)];
          bitset_wrapper_begin (vpos, vneg, x, invalid, unassign) {
            *x_it ^= *vpos_it;
            uint64_t cur = *vpos_it | *vneg_it;
            *invalid_it |= *unassign_it & (~cur);
            *unassign_it |= (~cur);
          }
          bitset_wrapper_end ();
        }
        uint64_t assign_sum = 0;
        bitset_wrapper_begin (prop_unsat, x, invalid, unsat, assign,
                              unassign) {
          *unsat_it = (~(*x_it)) & (~(*unassign_it));
          *prop_unsat_it |= *unsat_it;
          *assign_it = (~(*invalid_it)) & *unassign_it;
          assign_sum |= *assign_it;
          prop_unsat_sum &= *prop_unsat_it;
          invalid_sum |= *invalid_it;
        }
        bitset_wrapper_end ();
        if (assign_sum) {
          assign_counter = 0;
          for (unsigned i = 0; i < c->len; i++) {
            unsigned lit = c->lits[i];
            bitset vpos = pos[lit], vneg = pos[NOT (lit)];
            bitset_wrapper_begin (vpos, vneg, assign, x) {
              uint64_t cur = *vpos_it | *vneg_it;
              uint64_t mask = (~cur) & *assign_it;
              *vpos_it |= (~(*x_it)) & mask;
              *vneg_it |= *x_it & mask;
            }
            bitset_wrapper_end ();
          }
        } else
          assign_counter++;
      }
      if (invalid_sum) {
        queue[qr] = cidx;
        if (++qr >= nclauses)
          qr = 0;
        qcnt++;
        fail_prop++;
        continue;
      }
      ctick[cidx] = tick++;
    }
    if (assign_counter > nclauses) {
      kissat_ok (solver, "[[is]] cannot assign, disabled");
      is->disable = true;
      for (unsigned i = 0; i < nlits; i++)
        bitset_release (pos[i]);
      DEALLOC (pos, nlits);
      DEALLOC (ctick, nclauses);
      DEALLOC (queue, nclauses);
      bitset_release (prop_unsat);
      bitset_release (assign);
      bitset_release (unassign);
      bitset_release (invalid);
      bitset_release (sat);
      bitset_release (unsat);
      bitset_release (x);
      return;
    }
    while (qcnt > 0) {
      unsigned cidx = queue[ql];
      ql = (ql + 1) % nclauses;
      qcnt--;
      ctick[cidx] = tick++;
    }
    if (prop_unsat_sum == FILL) {
      uint64_t cur = (init << BITSET_BITS) | ((1 << BITSET_BITS) - 1);
      if ((cur & 0xfffff) == 0xfffff) {
        kissat_message (
            solver, "[is] @%08lx unsat, avg %.2f props, fail %.2f%%", cur,
            tot_prop * 1.0 / init, fail_prop * 100.0 / tot_prop);
        REPORT (0, 'I');
      }
      continue;
    }
    kissat_ok (solver, "[[is]] sat");
    int sat_idx = -1;
    bitset_find_zero (prop_unsat, sat_idx);
    assert (sat_idx != -1);
    for (unsigned i = 1; i < is->origin_vars; i++)
      if (bitset_get (pos[LIT (i)], sat_idx))
        is->model[i] = 1;
      else
        is->model[i] = -1;
    is->res = 10;
    for (unsigned i = 0; i < nlits; i++)
      bitset_release (pos[i]);
    DEALLOC (pos, nlits);
    DEALLOC (ctick, nclauses);
    DEALLOC (queue, nclauses);
    bitset_release (prop_unsat);
    bitset_release (assign);
    bitset_release (unassign);
    bitset_release (invalid);
    bitset_release (sat);
    bitset_release (unsat);
    bitset_release (x);
    return;
  }
  kissat_ok (solver, "[[is]] unsat");
  for (unsigned i = 0; i < nlits; i++)
    bitset_release (pos[i]);
  DEALLOC (pos, nlits);
  DEALLOC (ctick, nclauses);
  DEALLOC (queue, nclauses);
  bitset_release (prop_unsat);
  bitset_release (assign);
  bitset_release (unassign);
  bitset_release (invalid);
  bitset_release (sat);
  bitset_release (unsat);
  bitset_release (x);
  is->res = 20;
  solver->inconsistent = true;
}

int kissat_indepsup_sampling (kissat *solver) {
  indepsup *is = &(solver->indepsup);
  if (is->disable)
    return 0;
  if (!is->solver || !is->init)
    return 0;
  if (!GET_OPTION (indepsuprs))
    return 0;
  if (is->size > SAMPLE_LIMIT)
    return 0;
  if (is->size < BITSET_BITS)
    return 0;
  if (2 * is->size > solver->best_assigned)
    return 0;
  START (indepsupsampling);
  kissat_ok (solver, "[[is]] start sampling");
  unsigned nvars = is->origin_vars;
  unsigned nlits = is->origin_lits;
  unsigned nclauses = SIZE_STACK (is->x_clauses);
  struct is_clause **clauses = BEGIN_STACK (is->x_clauses);
  bitset *pos;
  unsigned *queue;
  CALLOC (pos, nlits);
  CALLOC (queue, nclauses);
  CALLOC (is->sampling_polar, nvars);
  if (!is->sampling_ctick) {
    CALLOC (is->sampling_ctick, nclauses);
    for (unsigned i = 0; i < nclauses; i++)
      is->sampling_ctick[i] = nclauses - i - 1;
  }
  unsigned *import_mark;
  CALLOC (import_mark, nvars);
  CALLOC (is->import_cnt, nclauses);
  for (unsigned i = 0; i < VARS; i++) {
    int eidx = PEEK_STACK (solver->export, i);
    if (eidx < 0 || eidx >= (int) is->origin_vars)
      continue;
    import_mark[eidx] = 1;
  }
  for (unsigned i = 0; i < nvars; i++)
    if (is->origin_indep[i])
      import_mark[i] = 1;
  for (unsigned i = 0; i < nclauses; i++) {
    struct is_clause *c = clauses[i];
    for (unsigned j = 0; j < c->len; j++)
      is->import_cnt[i] += import_mark[c->lits[j]];
  }
  SORT (unsigned, nclauses, is->sampling_ctick, LESS_IMPORT);
  DEALLOC (import_mark, nvars);
  DEALLOC (is->import_cnt, nclauses);
  unsigned *ctick = is->sampling_ctick;
  for (unsigned i = 0; i < nlits; i++)
    bitset_alloc (pos[i]);
  assert (is->size >= BITSET_BITS);
  INIT_STACK (is->worklist);
  for (unsigned i = 1; i < is->origin_vars; i++) {
    if (is->origin_indep[i])
      PUSH_STACK (is->worklist, i);
  }
  unsigned *indep = BEGIN_STACK (is->worklist);
  kissat_message (solver, "I: size %u", is->size);
  kissat_message (solver, "target: %u", solver->target_assigned);
  kissat_message (solver, "best: %u", solver->best_assigned);
  uint64_t tot_prop = 0, fail_prop = 0;
  bitset prop_unsat;
  bitset assign, unassign, invalid, sat, unsat, x;
  bitset_alloc (prop_unsat);
  bitset_alloc (assign);
  bitset_alloc (unassign);
  bitset_alloc (invalid);
  bitset_alloc (sat);
  bitset_alloc (unsat);
  bitset_alloc (x);
  for (uint64_t init = 0; init < 1; init++) {
    for (unsigned i = 0; i < is->size; i++) {
      bitset vpos = pos[LIT (indep[i])];
      bitset_fill_random (vpos);
    }
    if (GET_OPTION (issmpbias)) {
      for (unsigned i = 0; i < VARS; i++) {
        int eidx = PEEK_STACK (solver->export, i);
        if (eidx < 0 || eidx >= (int) is->origin_vars)
          continue;
        if (!is->origin_indep[eidx])
          continue;
        bitset vpos = pos[LIT (eidx)];
        // int value = BEST (i);
        int value = SAVED (i);
        if (value < 0)
          bitset_fill_biased_0 (vpos);
        if (value > 0)
          bitset_fill_biased_1 (vpos);
      }
    }
    for (unsigned i = 0; i < is->size; i++) {
      bitset vpos = pos[LIT (indep[i])];
      bitset vneg = pos[NOT (LIT (indep[i]))];
      bitset_wrapper_begin (vpos, vneg) { *vneg_it = ~(*vpos_it); }
      bitset_wrapper_end ();
    }
    for (unsigned i = 0; i < nclauses; i++)
      queue[ctick[i]] = i;
    unsigned ql = 0, qr = 0, qcnt = nclauses;
    bitset_clear (prop_unsat);
    unsigned tick = 0;
    uint64_t prop_unsat_sum = 0;
    unsigned assign_counter = 0;
    while (qcnt > 0 && prop_unsat_sum != FILL &&
           assign_counter <= nclauses) {
      prop_unsat_sum = FILL;
      tot_prop++;
      unsigned cidx = queue[ql];
      struct is_clause *c = clauses[cidx];
      if (++ql >= nclauses)
        ql = 0;
      qcnt--;
      bitset_clear (unassign);
      bitset_clear (invalid);
      uint64_t invalid_sum = 0;
      if (c->type == 0) {
        // normal clause
        bitset_clear (sat);
        bitset_fill (unsat);
        for (unsigned i = 0; i < c->len; i++) {
          unsigned lit = c->lits[i];
          bitset vpos = pos[lit], vneg = pos[NOT (lit)];
          bitset_wrapper_begin (sat, unsat, invalid, unassign, vpos, vneg) {
            *sat_it |= *vpos_it;
            *unsat_it &= *vneg_it;
            uint64_t cur = *vpos_it | *vneg_it;
            *invalid_it |= *unassign_it & (~cur);
            *unassign_it |= ~cur;
          }
          bitset_wrapper_end ();
        }
        uint64_t assign_sum = 0;
        bitset_wrapper_begin (prop_unsat, invalid, sat, unsat, assign,
                              unassign) {
          *invalid_it &= ~(*sat_it);
          *prop_unsat_it |= *unsat_it;
          *assign_it = (~(*sat_it)) & (~(*invalid_it)) & *unassign_it &
                       (~(*prop_unsat_it));
          assign_sum |= *assign_it;
          prop_unsat_sum &= *prop_unsat_it;
          invalid_sum |= *invalid_it;
        }
        bitset_wrapper_end ();
        if (assign_sum) {
          assign_counter = 0;
          for (unsigned i = 0; i < c->len; i++) {
            unsigned lit = c->lits[i];
            bitset vpos = pos[lit], vneg = pos[NOT (lit)];
            bitset_wrapper_begin (vpos, vneg, assign) {
              uint64_t cur = *vpos_it | *vneg_it;
              uint64_t mask = (~cur) & *assign_it;
              *vpos_it |= mask;
            }
            bitset_wrapper_end ();
          }
        } else
          assign_counter++;
      } else {
        // xor clause
        bitset_clear (x);
        for (unsigned i = 0; i < c->len; i++) {
          unsigned lit = c->lits[i];
          bitset vpos = pos[lit], vneg = pos[NOT (lit)];
          bitset_wrapper_begin (vpos, vneg, x, invalid, unassign) {
            *x_it ^= *vpos_it;
            uint64_t cur = *vpos_it | *vneg_it;
            *invalid_it |= *unassign_it & (~cur);
            *unassign_it |= (~cur);
          }
          bitset_wrapper_end ();
        }
        uint64_t assign_sum = 0;
        bitset_wrapper_begin (prop_unsat, x, invalid, unsat, assign,
                              unassign) {
          *unsat_it = (~(*x_it)) & (~(*unassign_it));
          *prop_unsat_it |= *unsat_it;
          *assign_it =
              (~(*invalid_it)) & *unassign_it & (~(*prop_unsat_it));
          assign_sum |= *assign_it;
          prop_unsat_sum &= *prop_unsat_it;
          invalid_sum |= *invalid_it;
        }
        bitset_wrapper_end ();
        if (assign_sum) {
          assign_counter = 0;
          for (unsigned i = 0; i < c->len; i++) {
            unsigned lit = c->lits[i];
            bitset vpos = pos[lit], vneg = pos[NOT (lit)];
            bitset_wrapper_begin (vpos, vneg, assign, x) {
              uint64_t cur = *vpos_it | *vneg_it;
              uint64_t mask = (~cur) & *assign_it;
              *vpos_it |= (~(*x_it)) & mask;
              *vneg_it |= *x_it & mask;
            }
            bitset_wrapper_end ();
          }
        } else
          assign_counter++;
      }
      if (invalid_sum) {
        queue[qr] = cidx;
        if (++qr >= nclauses)
          qr = 0;
        qcnt++;
        fail_prop++;
        continue;
      }
      ctick[cidx] = tick++;
    }
    if (assign_counter > nclauses) {
      kissat_message (solver, "[[is]] cannot assign, ignored");
      for (unsigned i = 0; i < nlits; i++)
        bitset_release (pos[i]);
      DEALLOC (pos, nlits);
      DEALLOC (queue, nclauses);
      DEALLOC (is->sampling_polar, nvars);
      RELEASE_STACK (is->worklist);
      bitset_release (prop_unsat);
      bitset_release (assign);
      bitset_release (unassign);
      bitset_release (invalid);
      bitset_release (sat);
      bitset_release (unsat);
      bitset_release (x);
      START (indepsupsampling);
      return 0;
    }
    while (qcnt > 0) {
      unsigned cidx = queue[ql];
      ql = (ql + 1) % nclauses;
      qcnt--;
      ctick[cidx] = tick++;
    }
    if (prop_unsat_sum != FILL) {
      kissat_ok (solver, "[[is]] sat");
      int sat_idx = -1;
      bitset_find_zero (prop_unsat, sat_idx);
      assert (sat_idx != -1);
      for (unsigned i = 1; i < is->origin_vars; i++)
        if (bitset_get (pos[LIT (i)], sat_idx))
          is->model[i] = 1;
        else
          is->model[i] = -1;
      is->res = 10;
      break;
    }
    double avg_assign = 0, avg_tot = 0;
    for (unsigned i = 0; i < VARS; i++) {
      int eidx = PEEK_STACK (solver->export, i);
      if (eidx < 0 || eidx >= (int) is->origin_vars)
        continue;
      unsigned elit = LIT (eidx);
      int cnt = 0;
      bitset_popcount (pos[elit], cnt);
      avg_assign += cnt;
      bitset_popcount (pos[NOT (elit)], cnt);
      avg_assign += cnt;
      avg_tot++;
    }
    avg_assign *= VARS / (1e-5 + avg_tot);
    avg_assign /= (1 << BITSET_BITS);
    if (GET_OPTION (issmpexpasgn))
      is->expect_assigned = avg_assign;
    if (is->smp_mode == 0) {
      unsigned best_assigned = 0;
      for (unsigned s = 0; s < (1 << BITSET_BITS); s++) {
        unsigned assigned = 0;
        for (unsigned i = 0; i < VARS; i++) {
          int eidx = PEEK_STACK (solver->export, i);
          if (eidx < 0 || eidx >= (int) is->origin_vars)
            continue;
          unsigned elit = LIT (eidx);
          int value = 0;
          if (bitset_get (pos[elit], s))
            value = 1;
          if (bitset_get (pos[NOT (elit)], s))
            value = -1;
          if (value)
            assigned++;
        }
        if (assigned > best_assigned) {
          value *best = solver->phases.sampling;
          for (unsigned i = 0; i < VARS; i++) {
            int eidx = PEEK_STACK (solver->export, i);
            if (eidx < 0 || eidx >= (int) is->origin_vars) {
              *best = 0;
              best++;
              continue;
            }
            unsigned elit = LIT (eidx);
            int value = 0;
            if (bitset_get (pos[elit], s))
              value = 1;
            if (bitset_get (pos[NOT (elit)], s))
              value = -1;
            *best = value;
            best++;
          }
          best_assigned = assigned;
          kissat_message (solver, "mode 0 sampling assigned: %u", assigned);
        }
      }
    } else if (is->smp_mode == 1) {
      for (unsigned i = 0; i < is->origin_vars; i++) {
        unsigned lit = LIT (i);
        int v = 0;
        bitset_popcount (pos[lit], v);
        is->sampling_polar[i] += v;
        bitset_popcount (pos[NOT (lit)], v);
        is->sampling_polar[i] -= v;
      }
      unsigned assigned = 0;
      value *best = solver->phases.sampling;
      for (unsigned i = 0; i < VARS; i++, best++) {
        int eidx = PEEK_STACK (solver->export, i);
        if (eidx < 0 || eidx >= (int) is->origin_vars)
          continue;
        int value = 0;
        if (is->sampling_polar[i] * 2 <= -(1 << BITSET_BITS))
          value = -1;
        if (is->sampling_polar[i] * 2 >= (1 << BITSET_BITS))
          value = 1;
        *best = value;
        if (value) {
          assigned++;
        }
      }
      kissat_message (solver, "mode 1 sampling assigned: %u", assigned);
    } else if (is->smp_mode == 2) {
      for (unsigned i = 0; i < is->origin_vars; i++) {
        unsigned lit = LIT (i);
        int v = 0;
        bitset_popcount (pos[lit], v);
        is->sampling_polar[i] += v;
        bitset_popcount (pos[NOT (lit)], v);
        is->sampling_polar[i] -= v;
      }
      unsigned assigned = 0;
      value *best = solver->phases.sampling;
      for (unsigned i = 0; i < VARS; i++, best++) {
        int eidx = PEEK_STACK (solver->export, i);
        if (eidx < 0 || eidx >= (int) is->origin_vars)
          continue;
        int value = 0;
        if (is->sampling_polar[i] / (1 << BITSET_BITS) < -is->smp_ratio)
          value = -1;
        if (is->sampling_polar[i] / (1 << BITSET_BITS) > is->smp_ratio)
          value = 1;
        *best = value;
        if (value) {
          assigned++;
        }
      }
      kissat_message (solver, "mode 2 sampling assigned: %u", assigned);
    }
  }
  for (unsigned i = 0; i < nlits; i++)
    bitset_release (pos[i]);
  DEALLOC (pos, nlits);
  DEALLOC (queue, nclauses);
  DEALLOC (is->sampling_polar, nvars);
  RELEASE_STACK (is->worklist);
  bitset_release (prop_unsat);
  bitset_release (assign);
  bitset_release (unassign);
  bitset_release (invalid);
  bitset_release (sat);
  bitset_release (unsat);
  bitset_release (x);
  STOP (indepsupsampling);
  return 1;
}

void flush_export_score (kissat *solver) {
  indepsup *is = &(solver->indepsup);
  if (is->done)
    return;
  for (unsigned i = 0; i < is->origin_vars; i++)
    is->export_score[i] = 0;
  double score_input = GET_OPTION (isbasescore) * 1e-6;
  if (is->size > 32)
    score_input *= powl (GET_OPTION (issizedecay) * 1e-6, is->size - 32);
  for (unsigned i = 0; i < is->origin_vars; i++)
    if (is->origin_indep[i])
      is->export_score[i] = score_input;
  double score_decay = GET_OPTION (isadjdecay) * 1e-6;
  for (int t = 0; t < 10; t++) {
    for (unsigned i = 1; i < is->origin_vars; i++) {
      if (is->origin_indep[i])
        continue;
      unsigned cnt = 0;
      double sum = 0;
      unsigned pos = LIT (i), neg = NOT (pos);
      for (all_stack (unsigned, cidx, is->origin_occur[pos])) {
        struct is_clause *c = PEEK_STACK (is->origin_clauses, cidx);
        for (unsigned j = 0; j < c->len; j++) {
          if (c->lits[j] == pos)
            continue;
          cnt++;
          sum += is->export_score[IDX (c->lits[j])] * score_decay;
        }
      }
      for (all_stack (unsigned, cidx, is->origin_occur[neg])) {
        struct is_clause *c = PEEK_STACK (is->origin_clauses, cidx);
        for (unsigned j = 0; j < c->len; j++) {
          if (c->lits[j] == neg)
            continue;
          cnt++;
          sum += is->export_score[IDX (c->lits[j])] * score_decay;
        }
      }
      is->export_score[i] = sum / cnt;
    }
  }
}

void flush_import_score (kissat *solver) {
  indepsup *is = &(solver->indepsup);
  for (unsigned i = 0; i < is->import_size; i++)
    is->import_score[i] = 0;
  for (unsigned i = 0; i < VARS; i++) {
    int eidx = PEEK_STACK (solver->export, i);
    if (0 < eidx && eidx < (int) is->origin_vars)
      is->import_score[i] = is->export_score[eidx];
  }
}

void kissat_indepsup_flush_score (kissat *solver) {
  indepsup *is = &(solver->indepsup);
  if (is->disable)
    return;
  if (!is->solver || !is->init)
    return;
  if (!GET_OPTION (indepsupbump))
    return;
  if (is->size > 128)
    return;
  if (is->import_size)
    DEALLOC (is->import_score, is->import_size);
  is->import_size = solver->size;
  CALLOC (is->import_score, is->import_size);
  REPORT (0, 'I');
  kissat_ok (solver, "[[is]] flush score");
  flush_export_score (solver);
  flush_import_score (solver);
  REPORT (0, 'I');
  kissat_ok (solver, "[[is]] flush score end");
}

void kissat_indepsup_core_bump (kissat *solver) {
  indepsup *is = &(solver->indepsup);
  if (is->disable)
    return;
  if (!is->solver || !is->init)
    return;
  if (!GET_OPTION (indepsupcorebump))
    return;
  for (unsigned i = 0; i < VARS; i++) {
    int eidx = PEEK_STACK (solver->export, i);
    if (eidx < 0 || eidx >= (int) is->origin_vars)
      continue;
    if (is->core_score[eidx] < is->core_score_limit)
      continue;
    int w = (int) (is->core_score[eidx]) / (int) (is->core_score_limit);
    kissat_bump_weighted_variable (solver, i, w);
  }
  for (unsigned i = 0; i < is->origin_vars; i++) {
    is->core_score[i] *= is->core_score_decay;
  }
}

int propagating (kissat *solver) {
  if (!GET_OPTION (indepsupprop))
    return 0;
  indepsup *is = &(solver->indepsup);
  if (is->size <= 24)
    return 1;
  if (is->size > 40)
    return 0;
  if (!is->bottleneck)
    return 0;
  int64_t nclauses = SIZE_STACK (is->x_clauses);
  if ((1ll << (is->size - 24)) * nclauses < 1e7)
    return 1;
  return 0;
}

int kissat_indepsup (kissat *solver, bool preprocess) {
  if (!GET_OPTION (indepsup) || solver->indepsup.disable) {
    return 0;
  }
  indepsup *is = &(solver->indepsup);
  collect_ticks (solver);
  if (is->init && propagating (solver)) {
    START (indepsup);
    REPORT (0, 'I');
    round_init (solver);
    prepare (solver);
    kissat_ok (solver, "[[is]] size %d", is->size);
    fast_implicit_search (solver);
    STOP (indepsup);
    START (indepsupprop);
    if (GET_OPTION (indepsupsingle))
      propagate_single (solver);
    else if (is->size >= BITSET_BITS && GET_OPTION (indepsupbitset))
      propagate_bitset (solver);
    else
      propagate (solver);
    STOP (indepsupprop);
    START (indepsup);
    round_release (solver);
    REPORT (0, 'I');
    STOP (indepsup);
    return is->res;
  }
  if (!preprocess)
    if (is->ticks_collected < 2 * is->min_ticks)
      return 0;
  if (is->done) {
    kissat_indepsup_core_bump (solver);
    return 0;
  }
  if (is->rounds > (unsigned) GET_OPTION (isroundlimit)) {
    kissat_indepsup_core_bump (solver);
    return 0;
  }
  kissat_message (solver, "[is] enter");
  START (indepsup);
  REPORT (0, 'I');
  kissat_ok (solver, "[[is]] start");
  if (!is->solver || !is->init)
    init (solver);
  round_init (solver);
  prepare (solver);
  kissat_ok (solver, "[[is]] size %d", is->size);
  if (preprocess) {
    if (GET_OPTION (indepsuplucky))
      lucky_search (solver);
    explicit_search (solver);
  }
  implicit_search (solver);
  if (!preprocess && propagating (solver)) {
    fast_implicit_search (solver);
    STOP (indepsup);
    START (indepsupprop);
    if (GET_OPTION (indepsupsingle))
      propagate_single (solver);
    else if (is->size >= BITSET_BITS && GET_OPTION (indepsupbitset))
      propagate_bitset (solver);
    else
      propagate (solver);
    STOP (indepsupprop);
    START (indepsup);
  }
  kissat_indepsup_flush_score (solver);
  kissat_indepsup_core_bump (solver);
  flush (solver);
  round_release (solver);
  kissat_ok (solver, "[[is]] end, size %d", is->size);
  REPORT (0, 'I');
  STOP (indepsup);
  return is->res;
}