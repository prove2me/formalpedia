-- Prove2me | solution 1 for Auto.aux_whitney_strip_from_coordinate_kill
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:55:30.985911+00:00
-- url     : https://prove2.me/submissions/7f204072-b3a9-4eb5-b7b6-fdbfdc4ac064

import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution(F : EuclideanSpace ℝ (Fin 2) → ℂ) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) (hgap : (2 : ℝ) ^ 11 * s ≤ t)
    (hkill : ∀ (z : EuclideanSpace ℝ (Fin 2)) (q : Fin 2),
      64 * t⁻¹ < |z q| → F z = 0) :
    Function.support F ⊆ {z : EuclideanSpace ℝ (Fin 2) |
      |z 0 + z 1| ≤ (2 : ℝ)⁻¹ * s⁻¹} := by
  intro z hz
  simp only [Function.mem_support] at hz
  have h0 : |z 0| ≤ 64 * t⁻¹ := by
    by_contra h; push_neg at h; exact hz (hkill z 0 h)
  have h1 : |z 1| ≤ 64 * t⁻¹ := by
    by_contra h; push_neg at h; exact hz (hkill z 1 h)
  simp only [Set.mem_setOf_eq]
  have hsum : |z 0 + z 1| ≤ 128 * t⁻¹ := by
    calc |z 0 + z 1| ≤ |z 0| + |z 1| := abs_add_le _ _
      _ ≤ 128 * t⁻¹ := by linarith
  have ht' : 128 * t⁻¹ ≤ (2 : ℝ)⁻¹ * s⁻¹ := by
    rw [show (128 : ℝ) * t⁻¹ = 128 / t by ring, show (2 : ℝ)⁻¹ * s⁻¹ = 1 / (2 * s) by field_simp]
    rw [div_le_div_iff₀ ht (by positivity)]
    norm_num at hgap
    linarith
  linarith
