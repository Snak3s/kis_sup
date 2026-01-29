#include "stack.h"
#include "value.h"

struct kissat;

struct is_gate {
  unsigned type;
  unsigned lhs;
  unsigned arity;
  unsigned rhs[0];
};

struct is_clause {
  unsigned type;
  unsigned len;
  unsigned lits[0];
};

typedef STACK (struct is_gate *) is_gates;
typedef STACK (struct is_clause *) is_clauses;

struct indepsup {
  struct kissat *solver;

  bool disable;

  unsigned origin_vars;
  unsigned origin_lits;
  unsigned *origin_indep;
  unsigned *origin_mark;
  unsigned *origin_xmark;
  is_clauses origin_clauses;
  unsigneds *origin_occur;
  is_clauses x_clauses;

  unsigned import_size;
  double *export_score;
  double *import_score;
  double *core_score;
  double score_decay;
  double score_coef;
  double core_score_decay;
  double core_score_limit;

  double *sampling_polar;
  unsigned *sampling_ctick;
  int smp_mode;
  double smp_p_use;
  double smp_p_neg_pol;
  double smp_ratio;
  int restart_phase;
  unsigned *import_cnt;
  unsigned expect_assigned;

  unsigned res;
  int *model;

  unsigned vars;
  unsigned rounds;
  unsigned size;

  unsigned last_vars;
  unsigned vars_cnt;
  bool bottleneck;

  int64_t ticks_collected;
  int64_t ticks_limit;
  int64_t min_ticks;
  bool init;
  bool gates_imported;
  unsigned gates_cnt;
  unsigneds *gates_as_lhs;
  unsigneds *gates_as_rhs;
  bool done;

  is_gates gates;
  mark *mark;
  unsigneds worklist;
  unsigneds clause;
  unsigned *incidence;
};

typedef struct indepsup indepsup;

void kissat_indepsup_clone (struct kissat *solver);
void kissat_indepsup_release (struct kissat *solver);
void kissat_indepsup_flush_score (struct kissat *solver);
void kissat_indepsup_core_bump (struct kissat *solver);
int kissat_indepsup_sampling (struct kissat *solver);
int kissat_indepsup (struct kissat *solver, bool working);