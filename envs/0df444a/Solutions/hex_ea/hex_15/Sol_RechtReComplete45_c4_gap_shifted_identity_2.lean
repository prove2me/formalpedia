-- Prove2me | solution 2 for RechtReComplete45.c4_gap_shifted_identity
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T20:58:44.44532+00:00
-- url     : https://prove2.me/submissions/3250c60c-0a92-4328-8424-00a190e93576

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z

open RechtReComplete45
theorem solution (y : Int) :
    c4Den (4 + y) - c4Num (4 + y) =
      2224 + y * (20208 + y * (31116 + y * (20656 + y * (6984 + y * (1188 + y * 81))))) := by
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
