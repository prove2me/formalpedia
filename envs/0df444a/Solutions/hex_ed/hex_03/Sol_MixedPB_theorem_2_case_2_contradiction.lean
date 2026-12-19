-- Prove2me | solution 1 for MixedPB.theorem_2_case_2_contradiction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T13:08:02.845656+00:00
-- url     : https://prove2.me/submissions/6813f1fe-e7f4-44ba-99ff-13711bfc4f17

import Theorems.hex_51.hex_64.Thm_MixedPB_value_based_cost_payment_le_of_support_ge

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (P₀' : Finset P) (vstar' α' β' : ℝ) (b' : Fin n → ℝ) (p : P)
    (N' : Finset (Fin n)) (hne : N'.Nonempty)
    (hsupp : ∀ q ∈ P₀', N'.card ≤ (supporters I q).card)
    (hb0 : ∀ i, 0 ≤ b' i) (hbsum : ∑ i, b' i = α' * I.budget)
    (hend : ∀ i, β' ≤ valueBasedPayment I I.cost P₀' vstar' i + b' i)
    (hp : α' * I.budget < I.cost p)
    (hviol : ∀ i ∈ N', voterSatisfaction I I.cost i P₀' + I.cost p ≤ (N'.card : ℝ) * β') :
    False := by
  have hkpos : 0 < N'.card := hne.card_pos
  have hk : (0 : ℝ) < N'.card := by exact_mod_cast hkpos
  -- every member of N' holds MES budget at least c(p)/|N'|
  have hbi : ∀ i ∈ N', I.cost p ≤ (N'.card : ℝ) * b' i := by
    intro i hi
    have h3 := MixedPB.value_based_cost_payment_le_of_support_ge I P₀' vstar' N'.card hkpos
      hsupp i
    have h3' : (N'.card : ℝ) * valueBasedPayment I I.cost P₀' vstar' i ≤
        voterSatisfaction I I.cost i P₀' := by
      have := mul_le_mul_of_nonneg_left h3 hk.le
      rwa [mul_div_cancel₀ _ hk.ne'] at this
    have := hviol i hi
    have := hend i
    nlinarith
  have hsum : (N'.card : ℝ) * I.cost p ≤ (N'.card : ℝ) * ∑ i ∈ N', b' i := by
    have h1 : ∑ _i ∈ N', I.cost p ≤ ∑ i ∈ N', (N'.card : ℝ) * b' i :=
      Finset.sum_le_sum hbi
    rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at h1
    exact h1
  have h2 : ∑ i ∈ N', b' i ≤ ∑ i, b' i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hb0 i
  have : I.cost p ≤ ∑ i ∈ N', b' i := le_of_mul_le_mul_left hsum hk
  linarith
