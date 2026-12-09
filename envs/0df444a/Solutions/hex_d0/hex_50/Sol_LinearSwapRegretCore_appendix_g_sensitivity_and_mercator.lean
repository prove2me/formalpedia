-- Prove2me | solution 1 for LinearSwapRegretCore.appendix_g_sensitivity_and_mercator
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T06:55:18.734008+00:00
-- url     : https://prove2.me/submissions/cc34f64e-86b9-460f-9f78-4a281dc5d6f3

import Definitions.hex_71.hex_53.Def_LinearSwapRegretCore_9FGTXD

open LinearSwapRegretCore

theorem solution (r : Int) (hr : 1 ≤ r) :
    (4 * (r * r) + r ≤ 5 * (r * r)) ∧
    (23581 * 15 < 34020 * 11 ∧ 4 * 16 > 1 * 15) := by
  have hr2 : r ≤ r * r := by
    have hd : 0 ≤ r * (r - 1) := Int.mul_nonneg (by omega) (by omega)
    rw [Int.mul_sub, Int.mul_one] at hd
    omega
  omega
