-- Prove2me | solution 1 for FoundationsML.ModelSelection.squared_hinge_loss_surrogate_condition
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:31:10.669377+00:00
-- url     : https://prove2.me/submissions/dc40ba09-234d-4369-ae66-3a5dd684aa90

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise

open FoundationsML.ModelSelection in
theorem solution {X : Type*} (η : X → ℝ) (x : X) (hη : η x ∈ Set.Icc (0 : ℝ) 1) (u : ℝ)
    (hmin : ∀ v, PhiLossPointwise η (fun t => (max 0 (1 + t)) ^ 2) x u ≤
      PhiLossPointwise η (fun t => (max 0 (1 + t)) ^ 2) x v) :
    |BayesScore η x| ^ (2 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 : ℝ) *
      (PhiLossPointwise η (fun t => (max 0 (1 + t)) ^ 2) x 0 -
        PhiLossPointwise η (fun t => (max 0 (1 + t)) ^ 2) x u) := by
  obtain ⟨h0, h1⟩ := hη
  have hv := hmin (2 * η x - 1)
  simp only [PhiLossPointwise, BayesScore] at hv ⊢
  have e1 : max 0 (1 + -(2 * η x - 1)) = 2 - 2 * η x := by
    rw [max_eq_right (by linarith)]; ring
  have e2 : max 0 (1 + (2 * η x - 1)) = 2 * η x := by
    rw [max_eq_right (by linarith)]; ring
  have e3 : max (0:ℝ) (1 + -0) = 1 := by norm_num
  have e4 : max (0:ℝ) (1 + 0) = 1 := by norm_num
  rw [e1, e2] at hv
  rw [e3, e4, Real.rpow_two, Real.rpow_two, sq_abs]
  nlinarith [hv]
