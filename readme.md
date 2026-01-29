kis_sup: Integrating Bit-packed Propagation into CDCL SAT Solving via Reasoning Support
---

#### Build

Our `kis_sup` is implemented based on `kissat` version 4.0.4. To build `kis_sup`, simply run:
```
./configure && make
```

#### Benchmarks

The `benchmarks` directory contains the CEC and cryptography benchmarks used in our experiment. There are 383 CEC instances and 96 cryptography instances, respectively. To evaluate a benchmark instance, run:
```
./build/kissat <file>
```