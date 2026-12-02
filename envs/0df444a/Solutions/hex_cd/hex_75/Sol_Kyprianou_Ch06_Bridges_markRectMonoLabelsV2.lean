-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.markRectMonoLabelsV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T10:04:33.50187+00:00
-- url     : https://prove2.me/submissions/d5774a28-76a3-426c-a0ce-f3f86e8b923e

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (L1 L2 : Set NNReal) (m : Set ExcursionMarkV2) (h : L1 ⊆ L2) :
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 ∧ a.2 ∈ m} ⊆
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ L2 ∧ a.2 ∈ m} := by
  intro a ha
  simp only [Set.mem_ofPred_eq] at ha ⊢
  exact ⟨h ha.1, ha.2⟩
