-- Prove2me | solution 1 for RechtReComplete45.counterexample_5_5_exact_1
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T20:58:31.155039+00:00
-- url     : https://prove2.me/submissions/c6ba3dd7-0e8c-4d7a-91f0-7e4a0fc03b0d

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z

open RechtReComplete45
theorem solution :
    f55Num 23 80 * 80000 = (-96387) * f55Den 80 := by
  first
    | decide
    | omega
    | (intros; decide)
    | (intros; omega)
    | grind
    | (intros; simp only []; decide)
    | (simp only []; decide +kernel)
    | decide +kernel
    | (intros; grind)
    | (unfold c4Num c4Den; grind)
    | (unfold c4Den; decide)
    | (simp only [c4Num, c4Den]; decide)
    | (simp only [f55Num, f55Den]; decide)
    | (unfold c4Den; omega)
    | (subst_vars; grind)
