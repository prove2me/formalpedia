-- Prove2me | solution 1 for IDPDilation.theorem_21_lp_value_convex
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:19:19.046382+00:00
-- url     : https://prove2.me/submissions/e4e51750-03bb-4a29-af39-c0420251c9f6

import Mathlib

theorem solution {mR k nR : ℕ} (X : Matrix (Fin mR) (Fin nR) ℝ)
    (Y : Matrix (Fin k) (Fin nR) ℝ) (bR : Fin mR → ℝ) (uR c : Fin nR → ℝ) :
    (∀ y : Fin k → ℝ, sInf {v : EReal | ∃ x : Fin nR → ℝ, X.mulVec x = bR ∧ Y.mulVec x = y ∧
        0 ≤ x ∧ x ≤ uR ∧ v = ((c ⬝ᵥ x : ℝ) : EReal)} ≠ ⊥) ∧
    Convex ℝ {q : (Fin k → ℝ) × ℝ | sInf {v : EReal | ∃ x : Fin nR → ℝ, X.mulVec x = bR ∧
        Y.mulVec x = q.1 ∧ 0 ≤ x ∧ x ≤ uR ∧ v = ((c ⬝ᵥ x : ℝ) : EReal)} ≤ (q.2 : EReal)} := by
  set S : (Fin k → ℝ) → Set EReal := fun y => {v : EReal | ∃ x : Fin nR → ℝ, X.mulVec x = bR ∧
    Y.mulVec x = y ∧ 0 ≤ x ∧ x ≤ uR ∧ v = ((c ⬝ᵥ x : ℝ) : EReal)} with hS
  refine ⟨?_, ?_⟩
  · intro y
    have hL : ((∑ j, min (c j) 0 * uR j : ℝ) : EReal) ≤ sInf (S y) := by
      apply le_sInf
      rintro v ⟨x, -, -, hx0, hxu, rfl⟩
      apply EReal.coe_le_coe_iff.mpr
      unfold dotProduct
      apply Finset.sum_le_sum
      intro j _
      have h0 : 0 ≤ x j := hx0 j
      have h1 : x j ≤ uR j := hxu j
      rcases le_total (c j) 0 with h | h
      · rw [min_eq_left h]; nlinarith
      · rw [min_eq_right h]; nlinarith
    intro hbot
    rw [hbot] at hL
    exact absurd hL (by simp)
  · intro q1 hq1 q2 hq2 a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hq1 hq2 ⊢
    apply le_of_forall_gt_imp_ge_of_dense
    intro z hz
    induction z using EReal.rec with
    | bot => exact absurd hz (not_lt_bot)
    | top => exact le_top
    | coe z =>
      have hz' : (a • q1 + b • q2).2 < z := EReal.coe_lt_coe_iff.mp hz
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hz'
      set ε := z - (a * q1.2 + b * q2.2) with hε
      have hεpos : 0 < ε := by rw [hε]; linarith
      obtain ⟨v1, ⟨x1, hX1, hY1, h01, hu1, rfl⟩, hv1⟩ :=
        sInf_lt_iff.mp (lt_of_le_of_lt hq1 (EReal.coe_lt_coe_iff.mpr
          (show q1.2 < q1.2 + ε by linarith)))
      obtain ⟨v2, ⟨x2, hX2, hY2, h02, hu2, rfl⟩, hv2⟩ :=
        sInf_lt_iff.mp (lt_of_le_of_lt hq2 (EReal.coe_lt_coe_iff.mpr
          (show q2.2 < q2.2 + ε by linarith)))
      have hv1' := EReal.coe_lt_coe_iff.mp hv1
      have hv2' := EReal.coe_lt_coe_iff.mp hv2
      have hmem : ((c ⬝ᵥ (a • x1 + b • x2) : ℝ) : EReal) ∈ S (a • q1 + b • q2).1 := by
        refine ⟨a • x1 + b • x2, ?_, ?_, ?_, ?_, rfl⟩
        · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hX1, hX2, ← add_smul,
            hab, one_smul]
        · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hY1, hY2]
          simp
        · intro j
          have e1 := mul_nonneg ha (h01 j)
          have e2 := mul_nonneg hb (h02 j)
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
          linarith
        · intro j
          have e1 := mul_le_mul_of_nonneg_left (hu1 j) ha
          have e2 := mul_le_mul_of_nonneg_left (hu2 j) hb
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          have : uR j = a * uR j + b * uR j := by rw [← add_mul, hab, one_mul]
          linarith
      refine (sInf_le hmem).trans (EReal.coe_le_coe_iff.mpr ?_)
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      nlinarith
