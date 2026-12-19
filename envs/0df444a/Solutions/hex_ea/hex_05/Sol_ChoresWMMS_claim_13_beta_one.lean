-- Prove2me | solution 1 for ChoresWMMS.claim_13_beta_one
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:05:28.414911+00:00
-- url     : https://prove2.me/submissions/ed41bcbd-9f41-42d9-b633-cbd24f1e775b

import Theorems.hex_8d.hex_df.Thm_ChoresWMMS_claim_13_lp_first
import Theorems.hex_f4.hex_63.Thm_ChoresWMMS_claim_13_lp_constraint
import Theorems.hex_95.hex_08.Thm_ChoresWMMS_claim_13_epsilon_chain
import Theorems.hex_37.hex_6f.Thm_ChoresWMMS_thm4_instance_counts

open ChoresWMMS Finset

theorem solution (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (k : ℕ) (hk : 4 / ε ^ 2 < k)
    (X : FractionalAllocation (T4Agent k) (T4Item k)) :
    (∀ i, 1 ≤ i → i + 1 ≤ k → 0 ≤ betaShare k X i ∧ betaShare k X i ≤ 1) ∧
    ((∀ a e, T4.inB 2 e = true → T4.agentGroup a ≠ 1 → X.f a e = 0) →
      betaShare k X 1 = 1 →
      ∃ a, T4.agentGroup a = 1 ∧ 2 - ε < fracCost (thm4Instance k) X a / T4.weight k 1) ∧
    (∀ p, 2 ≤ p → p ≤ k - 1 →
      (∀ a e, T4.isM2 p e = true → T4.agentGroup a ≠ p - 1 → T4.agentGroup a ≠ p →
        X.f a e = 0) →
      (∀ a e, (T4.inB (p + 1) e = true ∧ T4.itemGroup e = p + 1) → T4.agentGroup a ≠ p →
        X.f a e = 0) →
      betaShare k X p = 1 →
      ∃ a, T4.agentGroup a = p ∧ 2 - ε < fracCost (thm4Instance k) X a / T4.weight k p) := by
  obtain ⟨hk5, -, ⟨h4a, h4b, h4c⟩, -, -⟩ := claim_13_epsilon_chain ε hε0 hε1 k hk
  have h4eps : 4 / (2 : ℝ) ^ k < ε := by linarith
  have h1eps : 1 / (2 : ℝ) ^ k < ε := by
    have : 1 / (2 : ℝ) ^ k ≤ 4 / (2 : ℝ) ^ k :=
      div_le_div_of_nonneg_right (by norm_num) (by positivity)
    linarith
  -- 0 ≤ β_i ≤ 1
  have hβ : ∀ i, 1 ≤ i → i + 1 ≤ k → 0 ≤ betaShare k X i ∧ betaShare k X i ≤ 1 := by
    intro i hi1 hik
    have hNpos : (0 : ℝ) < ((2 : ℝ) ^ k) ^ i := by positivity
    have hcard := ((thm4_instance_counts k (by omega)).2.2.1 (i + 1) (by omega) hik).2
    unfold betaShare
    constructor
    · exact div_nonneg (Finset.sum_nonneg (fun a _ => Finset.sum_nonneg
        (fun e _ => X.nonneg a e))) hNpos.le
    · rw [div_le_one hNpos, Finset.sum_comm]
      calc ∑ e ∈ univ.filter (fun e : T4Item k => T4.isM2 (i + 1) e = true),
            ∑ a ∈ univ.filter (fun a : T4Agent k => T4.agentGroup a = i), X.f a e
          ≤ ∑ e ∈ univ.filter (fun e : T4Item k => T4.isM2 (i + 1) e = true), (1 : ℝ) := by
            refine Finset.sum_le_sum (fun e _ => ?_)
            rw [← X.sum_one e]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun a _ _ => X.nonneg a e)
        _ = ((2 : ℝ) ^ k) ^ i := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one, hcard]
            push_cast; simp
  refine ⟨hβ, ?_, ?_⟩
  · intro hzB hb1
    obtain ⟨a, ha, hbound⟩ := claim_13_lp_first ε hε0 hε1 k hk X hzB
    refine ⟨a, ha, ?_⟩
    rw [hb1] at hbound
    linarith
  · intro p hp2 hpk hzM hzT hbp
    obtain ⟨a, ha, hbound⟩ := claim_13_lp_constraint ε hε0 hε1 k hk X p hp2 hpk hzM hzT
    refine ⟨a, ha, ?_⟩
    have hprev := (hβ (p - 1) (by omega) (by omega)).2
    rw [hbp] at hbound
    linarith
