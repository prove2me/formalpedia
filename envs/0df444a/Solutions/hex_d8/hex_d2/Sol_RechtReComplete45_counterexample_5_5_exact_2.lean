-- Prove2me | solution 1 for RechtReComplete45.counterexample_5_5_exact_2
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T20:58:24.905615+00:00
-- url     : https://prove2.me/submissions/56f55d73-babf-42ac-8d9a-09f92a16e628

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z

open RechtReComplete45
theorem solution :
    f55Num 7 25 * 390625 = (-470844) * f55Den 25 := by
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
