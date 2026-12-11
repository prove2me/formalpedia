-- Prove2me | solution 1 for RechtReComplete45.c4_log_deriv_quad_pos
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T20:58:34.501636+00:00
-- url     : https://prove2.me/submissions/07da9444-b817-4626-b12e-9dca0c2244ac

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z

open RechtReComplete45
theorem solution (n : Int) : 3 * (3 * n * n - 8 * n + 6) = (3 * n - 4) * (3 * n - 4) + 2 := by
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
