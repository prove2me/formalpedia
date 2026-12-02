-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.markRectDisjointMarksV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T09:50:44.073514+00:00
-- url     : https://prove2.me/submissions/ce852649-4a1f-4fc5-ab08-fc24d99b066b

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (s1 s2 : Set NNReal) (m1 m2 : Set ExcursionMarkV2) (h : Disjoint m1 m2) :
    Disjoint {a : NNReal × ExcursionMarkV2 | a.1 ∈ s1 ∧ a.2 ∈ m1} {a : NNReal × ExcursionMarkV2 | a.1 ∈ s2 ∧ a.2 ∈ m2} := by
  rw [Set.disjoint_left]
  intro a ha hb
  simp only [Set.mem_ofPred_eq] at ha hb
  obtain ⟨_, h1⟩ := ha
  obtain ⟨_, h2⟩ := hb
  exact Set.disjoint_left.mp h h1 h2
