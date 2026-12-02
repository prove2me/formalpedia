-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.markRectMonoMarksV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T10:04:43.99218+00:00
-- url     : https://prove2.me/submissions/c27433a4-1608-468f-82a1-e813765c9329

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (L : Set NNReal) (m1 m2 : Set ExcursionMarkV2) (h : m1 ⊆ m2) :
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ L ∧ a.2 ∈ m1} ⊆
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ L ∧ a.2 ∈ m2} := by
  intro a ha
  simp only [Set.mem_ofPred_eq] at ha ⊢
  exact ⟨ha.1, h ha.2⟩
