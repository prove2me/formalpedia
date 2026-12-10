-- Prove2me | solution 1 for F140GrassmannPolarSNF.w5_q45_exact_check
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T23:41:22.442798+00:00
-- url     : https://prove2.me/submissions/a0300222-efd1-45a6-b5a3-3866567d4958

import Mathlib.Tactic

theorem solution :
    (5 + 1) * (5 * 5 + 1) = 156 ∧
    (5 * (5 - 1) * (5 - 1) : Int) / 2 = 40 ∧
    (5 * 5 + 1) * (5 + 1) * (5 + 1) = 936 := by
  norm_num
