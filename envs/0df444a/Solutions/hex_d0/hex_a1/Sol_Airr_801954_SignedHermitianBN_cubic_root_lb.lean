-- Prove2me | solution 1 for Airr_801954.SignedHermitianBN.cubic_root_lb
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:07:23.924591+00:00
-- url     : https://prove2.me/submissions/033798e5-b11a-474c-af36-3b6e0150beae

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

theorem solution :
    100 * (524479 : Int) ^ 3 - 36 * 524479 ^ 2 * 1000000 -
      524479 * 1000000 ^ 2 - 4 * 1000000 ^ 3 < 0 := by norm_num
