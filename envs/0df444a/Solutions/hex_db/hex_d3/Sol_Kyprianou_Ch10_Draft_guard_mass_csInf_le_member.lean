-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.guard_mass_csInf_le_member
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-06T07:08:21.54032+00:00
-- url     : https://prove2.me/submissions/ab62d6e6-5f80-4a85-a0a1-233cf832a803

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory
theorem solution :
    ∀ (s : Set Kyprianou.Ch10.Mass) (a : Kyprianou.Ch10.Mass),
      a ∈ s → sInf s ≤ a := by
  intro s a ha
  exact csInf_le (OrderBot.bddBelow s) ha
