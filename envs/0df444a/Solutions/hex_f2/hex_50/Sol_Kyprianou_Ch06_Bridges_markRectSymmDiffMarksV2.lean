-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.markRectSymmDiffMarksV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T10:18:42.367821+00:00
-- url     : https://prove2.me/submissions/5a7380ed-090d-40b9-9ce7-5cf3fac1fb1a

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (L : Set NNReal) (m1 m2 : Set ExcursionMarkV2) :
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ L ∧ a.2 ∈ (m1 \ m2) ∪ (m2 \ m1)} =
    ({a : NNReal × ExcursionMarkV2 | a.1 ∈ L ∧ a.2 ∈ m1} \ {a : NNReal × ExcursionMarkV2 | a.1 ∈ L ∧ a.2 ∈ m2}) ∪
    ({a : NNReal × ExcursionMarkV2 | a.1 ∈ L ∧ a.2 ∈ m2} \ {a : NNReal × ExcursionMarkV2 | a.1 ∈ L ∧ a.2 ∈ m1}) := by
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_union]
  constructor
  · rintro ⟨hmL, hU⟩
    cases hU with
    | inl h12 =>
      exact Or.inl ⟨⟨hmL, h12.1⟩, fun hcon => h12.2 hcon.2⟩
    | inr h21 =>
      exact Or.inr ⟨⟨hmL, h21.1⟩, fun hcon => h21.2 hcon.2⟩
  · rintro (⟨⟨hmL, h1⟩, hcon⟩ | ⟨⟨hmL, h2⟩, hcon⟩)
    · exact ⟨hmL, Or.inl ⟨h1, fun h2 => hcon ⟨hmL, h2⟩⟩⟩
    · exact ⟨hmL, Or.inr ⟨h2, fun h1 => hcon ⟨hmL, h1⟩⟩⟩
