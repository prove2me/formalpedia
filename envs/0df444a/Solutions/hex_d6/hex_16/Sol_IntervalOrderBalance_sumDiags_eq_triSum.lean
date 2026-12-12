-- Prove2me | solution 1 for IntervalOrderBalance.sumDiags_eq_triSum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:22:21.010934+00:00
-- url     : https://prove2.me/submissions/9b0d85ee-1e4e-4e50-9cf5-45a8d2b475f1

import Definitions.hex_99.hex_a6.Def_IntervalOrderBalanceCore_9TT8J0
import Theorems.hex_7d.hex_7c.Thm_IntervalOrderBalance_triSum_succ_N

open IntervalOrderBalance

theorem solution (f : Nat → Nat) (N : Nat) :
    sumDiags f N = triSum f N N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [sumDiags, triSum]
    rw [ih, triSum_succ_N f N N (Nat.le_refl N)]
    simp only [rowDiagPrefix]
    have h1 : N + 1 - N = 1 := by omega
    have h2 : N - N = 0 := by omega
    rw [h1, h2]
    simp only [partialSum, Nat.zero_add]
    omega
