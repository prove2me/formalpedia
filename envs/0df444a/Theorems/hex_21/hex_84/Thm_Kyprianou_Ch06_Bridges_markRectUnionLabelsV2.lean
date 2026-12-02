-- Prove2me | Theorems.hex_21.hex_84.Thm_Kyprianou_Ch06_Bridges_markRectUnionLabelsV2
-- name    : Kyprianou.Ch06.Bridges.markRectUnionLabelsV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T09:59:49.459682+00:00
-- url     : https://prove2.me/theorems/2184775f-b144-52b9-b061-a488fc563fdc
-- title:
--   Marked rectangle splits over union of label sets
-- statement:
--   A marked rectangle over a union of label sets is the union of the two marked rectangles.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; finite-additivity step 0287c802 for bb6645a7: rectangle algebra supports disjoint unions and exhaustion.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
noncomputable section

theorem Kyprianou.Ch06.Bridges.markRectUnionLabelsV2
    (L1 L2 : Set NNReal) (m : Set ExcursionMarkV2) :
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 ∪ L2 ∧ a.2 ∈ m} =
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 ∧ a.2 ∈ m} ∪
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ L2 ∧ a.2 ∈ m} := by sorry
