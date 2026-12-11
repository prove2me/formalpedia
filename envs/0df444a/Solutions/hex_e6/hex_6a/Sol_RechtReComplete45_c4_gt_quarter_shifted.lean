-- Prove2me | solution 1 for RechtReComplete45.c4_gt_quarter_shifted
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T20:58:41.371563+00:00
-- url     : https://prove2.me/submissions/7679795c-7bc4-47f1-adb6-c2c1440ff962

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z

open RechtReComplete45
theorem solution (y : Int) :
    4 * c4Num (4 + y) - c4Den (4 + y) =
      96080 + y * (164112 + y * (111732 + y * (37904 + y * (6408 + y * 432)))) := by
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
