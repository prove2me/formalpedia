-- Prove2me | solution 1 for BraidLogConcavityCore.ramp_sync_of_diff_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:04:59.77536+00:00
-- url     : https://prove2.me/submissions/4df5e6cb-db12-422c-b8ba-4349dcba75c0

import Definitions.hex_b4.hex_47.Def_BraidLogConcavityCore_9PVBDN

open BraidLogConcavityCore

theorem solution (k bm b bp : Int)
    (hdiff : k * (bp - b) ≤ (k + 2) * (b - bm)) :
    k * bp + (k + 2) * bm ≤ 2 * (k + 1) * b := by
  simp only [Int.mul_sub, Int.add_mul, Int.mul_add, Int.mul_one] at hdiff ⊢
  have h1 : 2 * k * b = 2 * (k * b) := Int.mul_assoc 2 k b
  omega
