-- Prove2me | solution 1 for IntervalOrderBalance.triSum_le_sq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:22:54.170341+00:00
-- url     : https://prove2.me/submissions/eb32a01c-3620-4420-946c-67ecbe0cbd5a

import Definitions.hex_99.hex_a6.Def_IntervalOrderBalanceCore_9TT8J0
import Theorems.hex_55.hex_01.Thm_IntervalOrderBalance_partialSum_mono

open IntervalOrderBalance

theorem solution (f : Nat → Nat) (N k : Nat) (hk : k ≤ N) :
    triSum f N k ≤ partialSum f k * partialSum f N := by
  induction k with
  | zero => simp [triSum, partialSum]
  | succ k ih =>
    simp only [triSum, partialSum]
    have h1 := ih (Nat.le_of_succ_le hk)
    have h2 : f k * partialSum f (N - k) ≤ f k * partialSum f N :=
      Nat.mul_le_mul_left _ (partialSum_mono f (Nat.sub_le N k))
    rw [Nat.add_mul]
    omega
