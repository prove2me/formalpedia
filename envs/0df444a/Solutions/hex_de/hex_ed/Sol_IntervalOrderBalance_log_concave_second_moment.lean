-- Prove2me | solution 1 for IntervalOrderBalance.log_concave_second_moment
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:23:10.798278+00:00
-- url     : https://prove2.me/submissions/28ebf4b4-564c-4d91-9fbb-0f6611adf435

import Definitions.hex_99.hex_a6.Def_IntervalOrderBalanceCore_9TT8J0
import Theorems.hex_50.hex_f7.Thm_IntervalOrderBalance_outer_dom_of_lc
import Theorems.hex_c7.hex_8c.Thm_IntervalOrderBalance_rowDiagPrefix_ge
import Theorems.hex_d6.hex_16.Thm_IntervalOrderBalance_sumDiags_eq_triSum
import Theorems.hex_ed.hex_b1.Thm_IntervalOrderBalance_triSum_le_sq

open IntervalOrderBalance

theorem solution (f : Nat → Nat) (N : Nat)
    (hpos : ∀ k, k < N → 0 < f k)
    (hlc : ∀ k, k + 2 < N → f k * f (k + 2) ≤ f (k + 1) * f (k + 1)) :
    f 0 * partialMoment f N ≤ partialSum f N * partialSum f N := by
  have houter := outer_dom_of_lc f N hpos hlc
  have h1 : ∀ M ≤ N, f 0 * partialMoment f M ≤ sumDiags f M := by
    intro M
    induction M with
    | zero => intro _; simp [partialMoment, sumDiags]
    | succ M ih =>
      intro hMN
      simp only [partialMoment, sumDiags]
      rw [Nat.mul_add]
      have hprev := ih (Nat.le_of_succ_le hMN)
      have hdiag : (M + 1) * (f 0 * f M) ≤ rowDiagPrefix f M (M + 1) := by
        apply rowDiagPrefix_ge
        intro i hi
        have := houter (M - i) i (by omega)
        have heq : i + (M - i) = M := by omega
        rw [heq] at this
        exact this
      have hcomm : f 0 * ((M + 1) * f M) = (M + 1) * (f 0 * f M) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (f 0) (M + 1), Nat.mul_assoc]
      rw [hcomm]
      omega
  have hN := h1 N (Nat.le_refl N)
  rw [sumDiags_eq_triSum] at hN
  exact Nat.le_trans hN (triSum_le_sq f N N (Nat.le_refl N))
