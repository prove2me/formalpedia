-- Prove2me | solution 2 for RechtReComplete45.c4_log_deriv_quad_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:27:35.713847+00:00
-- url     : https://prove2.me/submissions/ec1f89c6-f903-4dc6-899b-356521bcba77

import Definitions.hex_c9.hex_52.Def_RechtReComplete45_9EP97Z

open RechtReComplete45

theorem solution (n : Int) : 3 * (3 * n * n - 8 * n + 6) = (3 * n - 4) * (3 * n - 4) + 2 := by
  grind
