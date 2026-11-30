-- Prove2me | solution 1 for FoundationsML.ModelSelection.hinge_loss_surrogate_condition
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:13:38.905431+00:00
-- url     : https://prove2.me/submissions/d9898bad-6f49-4735-a3a8-62f3babf09ba

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise

open FoundationsML.ModelSelection in
theorem solution {X : Type*} (η : X → ℝ) (x : X) (hη : η x ∈ Set.Icc (0 : ℝ) 1) (u : ℝ)
    (hmin : ∀ v, PhiLossPointwise η (fun t => max 0 (1 + t)) x u ≤
      PhiLossPointwise η (fun t => max 0 (1 + t)) x v) :
    |BayesScore η x| ^ (1 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 : ℝ) *
      (PhiLossPointwise η (fun t => max 0 (1 + t)) x 0 -
        PhiLossPointwise η (fun t => max 0 (1 + t)) x u) := by
  obtain ⟨h0, h1⟩ := hη
  have hp := hmin 1
  have hm := hmin (-1)
  simp only [PhiLossPointwise, BayesScore, Real.rpow_one] at hp hm ⊢
  norm_num at hp hm ⊢
  rw [abs_le]
  constructor <;> linarith
