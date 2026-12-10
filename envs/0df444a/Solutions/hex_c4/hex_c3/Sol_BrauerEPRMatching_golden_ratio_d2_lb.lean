-- Prove2me | solution 1 for BrauerEPRMatching.golden_ratio_d2_lb
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T06:01:17.132255+00:00
-- url     : https://prove2.me/submissions/446f03e4-7b39-4480-928c-278cc969b278

import Mathlib.Tactic

theorem solution :
    (4 : Int) * 809 * 809 - 2 * 809 * 1000 - 1000 * 1000 < 0 := by norm_num
