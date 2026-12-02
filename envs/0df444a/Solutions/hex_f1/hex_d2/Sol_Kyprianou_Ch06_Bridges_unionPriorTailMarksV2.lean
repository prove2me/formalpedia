-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.unionPriorTailMarksV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T09:31:15.340449+00:00
-- url     : https://prove2.me/submissions/518a8453-2f6a-437e-89ab-d956f54060f4

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (s : NNReal) :
    {a : NNReal × ExcursionMarkV2 | a.1 <= s} ∪ {a : NNReal × ExcursionMarkV2 | s < a.1} = Set.univ := by
  apply Set.eq_univ_of_forall
  intro a
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  by_cases h : a.1 <= s
  · exact Or.inl h
  · exact Or.inr (lt_of_not_ge h)
