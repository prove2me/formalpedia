-- Prove2me | solution 1 for IntervalOrderBalance.rowDiagPrefix_ge
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:21:47.763887+00:00
-- url     : https://prove2.me/submissions/81e8a3d1-2ea9-4109-8af7-78ba8b2af098

import Definitions.hex_99.hex_a6.Def_IntervalOrderBalanceCore_9TT8J0

open IntervalOrderBalance

theorem solution (f : Nat → Nat) (n k : Nat)
    (h : ∀ i < k, f 0 * f n ≤ f i * f (n - i)) :
    k * (f 0 * f n) ≤ rowDiagPrefix f n k := by
  induction k with
  | zero => simp [rowDiagPrefix]
  | succ k ih =>
    simp only [rowDiagPrefix]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    have hmul : (k + 1) * (f 0 * f n) = k * (f 0 * f n) + f 0 * f n := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
