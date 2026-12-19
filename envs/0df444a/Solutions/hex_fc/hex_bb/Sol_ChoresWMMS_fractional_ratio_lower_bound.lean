-- Prove2me | solution 1 for ChoresWMMS.fractional_ratio_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:02:27.246763+00:00
-- url     : https://prove2.me/submissions/e9faebc0-fa82-43f9-aefa-60b49942bbf0

import Theorems.hex_f4.hex_63.Thm_ChoresWMMS_claim_13_lp_constraint
import Theorems.hex_0e.hex_09.Thm_ChoresWMMS_theorem_4_final_step

open ChoresWMMS Finset

theorem solution (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (k : ℕ) (hk : 4 / ε ^ 2 < k)
    (X : FractionalAllocation (T4Agent k) (T4Item k))
    (hzM : ∀ p, 2 ≤ p → p ≤ k - 1 → ∀ a e, T4.isM2 p e = true → T4.agentGroup a ≠ p - 1 →
      T4.agentGroup a ≠ p → X.f a e = 0)
    (hzT : ∀ p, 2 ≤ p → p ≤ k - 1 → ∀ a e, (T4.inB (p + 1) e = true ∧ T4.itemGroup e = p + 1) →
      T4.agentGroup a ≠ p → X.f a e = 0)
    (hβ1 : ∀ i, 1 ≤ i → i ≤ k - 1 → betaShare k X i < 1) :
    ∃ a, 2 - 4 / (2 : ℝ) ^ k - 1 / ((k : ℝ) - 2) <
        fracCost (thm4Instance k) X a / T4.weight k (T4.agentGroup a) ∧
      2 - ε < fracCost (thm4Instance k) X a / T4.weight k (T4.agentGroup a) := by
  have hβ0 : ∀ i, 1 ≤ i → i ≤ k - 1 → 0 ≤ betaShare k X i := by
    intro i _ _
    unfold betaShare
    apply div_nonneg
    · exact Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun e _ => X.nonneg a e))
    · positivity
  obtain ⟨⟨i, hi2, hik, hlt⟩, hfin⟩ := theorem_4_final_step ε hε0 hε1 k hk (betaShare k X)
    (fun i => 2 - 4 / (2 : ℝ) ^ k + betaShare k X i - betaShare k X (i - 1)) hβ0 hβ1
    (fun i _ _ => le_rfl)
  obtain ⟨a, ha, hbound⟩ := claim_13_lp_constraint ε hε0 hε1 k hk X i hi2 hik
    (hzM i hi2 hik) (hzT i hi2 hik)
  refine ⟨a, ?_, ?_⟩
  · rw [ha]; linarith
  · rw [ha]; linarith
