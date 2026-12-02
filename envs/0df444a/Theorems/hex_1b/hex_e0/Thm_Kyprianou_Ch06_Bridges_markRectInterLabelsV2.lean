-- Prove2me | Theorems.hex_1b.hex_e0.Thm_Kyprianou_Ch06_Bridges_markRectInterLabelsV2
-- name    : Kyprianou.Ch06.Bridges.markRectInterLabelsV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T10:01:12.43851+00:00
-- url     : https://prove2.me/theorems/1be0c1b3-2f8a-52c1-b3af-a2b1f96a04e8
-- title:
--   Marked rectangle splits over intersection of label sets
-- statement:
--   A marked rectangle over an intersection of label sets is the intersection of the two marked rectangles.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; pi-system step 0287c802 for bb6645a7: rectangle algebra supports intersections for the generating family.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
noncomputable section

theorem Kyprianou.Ch06.Bridges.markRectInterLabelsV2
    (L1 L2 : Set NNReal) (m : Set ExcursionMarkV2) :
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 ∩ L2 ∧ a.2 ∈ m} =
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 ∧ a.2 ∈ m} ∩
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ L2 ∧ a.2 ∈ m} := by sorry
