-- Prove2me | solution 1 for FoundationsML.ModelSelection.hinge_phi_loss_pointwise_min
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:09:43.257051+00:00
-- url     : https://prove2.me/submissions/03b09cc6-8d37-4d7c-8998-38710e35542a

import Mathlib

theorem solution (η : ℝ) (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    (∀ u : ℝ, 2 * min η (1 - η) ≤ η * max 0 (1 + -u) + (1 - η) * max 0 (1 + u)) ∧
      ∃ u : ℝ, (u = 1 ∨ u = -1) ∧
        η * max 0 (1 + -u) + (1 - η) * max 0 (1 + u) = 2 * min η (1 - η) := by
  obtain ⟨h0, h1⟩ := hη
  refine ⟨fun u => ?_, ?_⟩
  · have a1 := le_max_right (0 : ℝ) (1 + -u)
    have a2 := le_max_left (0 : ℝ) (1 + -u)
    have b1 := le_max_right (0 : ℝ) (1 + u)
    have b2 := le_max_left (0 : ℝ) (1 + u)
    rcases le_total η (1 - η) with hle | hle
    · rw [min_eq_left hle]
      rcases le_total u 1 with hu | hu
      · nlinarith [mul_le_mul_of_nonneg_left a1 h0, mul_le_mul_of_nonneg_left b1 (by linarith : (0:ℝ) ≤ 1 - η)]
      · nlinarith [mul_le_mul_of_nonneg_left a2 h0, mul_le_mul_of_nonneg_left b1 (by linarith : (0:ℝ) ≤ 1 - η)]
    · rw [min_eq_right hle]
      rcases le_total u (-1) with hu | hu
      · nlinarith [mul_le_mul_of_nonneg_left a1 h0, mul_le_mul_of_nonneg_left b2 (by linarith : (0:ℝ) ≤ 1 - η)]
      · nlinarith [mul_le_mul_of_nonneg_left a1 h0, mul_le_mul_of_nonneg_left b1 (by linarith : (0:ℝ) ≤ 1 - η)]
  · rcases le_total η (1 - η) with hle | hle
    · refine ⟨-1, Or.inr rfl, ?_⟩
      rw [min_eq_left hle]; norm_num; ring
    · refine ⟨1, Or.inl rfl, ?_⟩
      rw [min_eq_right hle]; norm_num; ring
