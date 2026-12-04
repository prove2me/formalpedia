-- Prove2me | solution 1 for OnlineListLabeling.proposition4_intervalInverseMargin
-- status  : ACCEPTED   (prove)
-- author  : @ajhconway
-- created : 2026-12-03T22:02:30.327572+00:00
-- url     : https://prove2.me/submissions/454ce721-b47e-4a18-a02b-72a1881c1eef

import Theorems.hex_4b.hex_dc.Thm_OnlineListLabeling_proposition3_unitInverseMargin

open OnlineListLabeling

private theorem scaledMargin (center radius : ℝ) (hr : 0 < radius) (z : ℝ) :
    margin center radius (center + radius * z) = radius * margin 0 1 z := by
  unfold margin
  rw [show center + radius * z - center = radius * z by ring,
    abs_mul, abs_of_pos hr, sub_zero]
  ring

private theorem scaledWalk (center radius : ℝ) (hr : 0 < radius) (choose : Choices) :
    ∀ i (path : Fin i → Bool),
      zenoWalk center radius choose i path = center + radius * zenoWalk 0 1 choose i path := by
  intro i
  induction i with
  | zero =>
      intro path
      simp [zenoWalk]
  | succ i ih =>
      intro path
      simp only [zenoWalk, ih, scaledMargin center radius hr]
      split <;> ring

theorem solution :
    ∀ K : ℝ, 0 ≤ K → ∃ C : ℝ, 0 < C ∧
      ∀ (center radius δ : ℝ) (ℓ : ℕ), 0 < radius → 0 < δ → δ ≤ 1 / 2 →
        (ℓ : ℝ) * δ ^ 2 ≤ K → ∀ choose : Choices, BoundedChoices δ choose →
          inverseMarginMean center radius choose ℓ ≤ C / radius := by
  intro K hK
  obtain ⟨C, hC, hunit⟩ := proposition3_unitInverseMargin K hK
  refine ⟨C, hC, ?_⟩
  intro center radius δ ℓ hr hδ hhalf hℓ choose hc
  have hscale : inverseMarginMean center radius choose ℓ =
      radius⁻¹ * inverseMarginMean 0 1 choose ℓ := by
    unfold inverseMarginMean mean
    simp only [scaledWalk center radius hr choose, scaledMargin center radius hr,
      mul_inv, ← Finset.mul_sum, mul_div_assoc]
  rw [hscale, div_eq_mul_inv, mul_comm C]
  exact mul_le_mul_of_nonneg_left (hunit δ ℓ hδ hhalf hℓ choose hc) (inv_nonneg.mpr hr.le)
