-- Prove2me | solution 1 for FoundationsML.ModelSelection.phi_loss_pointwise_monotone_of_eta_zero_one
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:14:37.890286+00:00
-- url     : https://prove2.me/submissions/ed137bd3-e493-4511-8c3e-3a3ee060fc1f

import Mathlib
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise

open FoundationsML.ModelSelection in
theorem solution {X : Type*} (η : X → ℝ) (Φ : ℝ → ℝ) (hΦmono : Monotone Φ) (x : X) :
    (η x = 0 → Monotone (fun u => PhiLossPointwise η Φ x u) ∧
        ∀ u, PhiLossPointwise η Φ x u = Φ u) ∧
      (η x = 1 → Antitone (fun u => PhiLossPointwise η Φ x u) ∧
        ∀ u, PhiLossPointwise η Φ x u = Φ (-u)) := by
  refine ⟨fun h0 => ?_, fun h1 => ?_⟩
  · have e : ∀ u, PhiLossPointwise η Φ x u = Φ u := fun u => by
      simp [PhiLossPointwise, h0]
    refine ⟨fun a b hab => ?_, e⟩
    simp only [e]; exact hΦmono hab
  · have e : ∀ u, PhiLossPointwise η Φ x u = Φ (-u) := fun u => by
      simp [PhiLossPointwise, h1]
    refine ⟨fun a b hab => ?_, e⟩
    simp only [e]; exact hΦmono (neg_le_neg hab)
