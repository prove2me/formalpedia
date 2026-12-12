-- Prove2me | solution 1 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm63_s5_8_25_denominators_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T08:48:20.643185+00:00
-- url     : https://prove2.me/submissions/f2758fef-821f-47ef-a3a5-c6b74108e72c

import Mathlib

theorem solution :
    (0 : Int) < 25 - 8 ∧
    (0 : Int) < 25 - 2 * 8 ∧
    8 * 2 < 17 ∧
    0 < 17 * 25 - 8 * 25 - 8 * 17 := by norm_num
