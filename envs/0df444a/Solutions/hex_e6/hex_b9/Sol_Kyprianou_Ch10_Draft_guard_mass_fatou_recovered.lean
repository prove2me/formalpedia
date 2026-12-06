-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.guard_mass_fatou_recovered
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T07:08:21.57296+00:00
-- url     : https://prove2.me/submissions/1e0c15cf-e14e-4e18-a9cc-793bfbca9525

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory
theorem solution :
    ∀ (s : Set Kyprianou.Ch10.Mass) (δ a : Kyprianou.Ch10.Mass),
      s.Nonempty → (∀ b ∈ s, δ ≤ b) →
        ((a ∈ s → sInf s ≤ a) ∧ ((∀ b ∈ s, a ≤ b) → a ≤ sInf s)) := by
  intro s δ a hne hδ
  refine ⟨?_, ?_⟩
  · intro ha
    exact csInf_le (OrderBot.bddBelow s) ha
  · intro ha
    exact le_csInf hne ha
