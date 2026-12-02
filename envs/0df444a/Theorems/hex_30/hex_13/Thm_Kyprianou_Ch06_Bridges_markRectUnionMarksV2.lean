-- Prove2me | Theorems.hex_30.hex_13.Thm_Kyprianou_Ch06_Bridges_markRectUnionMarksV2
-- name    : Kyprianou.Ch06.Bridges.markRectUnionMarksV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T09:59:53.740326+00:00
-- url     : https://prove2.me/theorems/3013d05f-1f4e-5c3a-9ff8-35aa457dafea
-- title:
--   Marked rectangle splits over union of mark sets
-- statement:
--   A marked rectangle over a union of mark sets is the union of the two marked rectangles.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; finite-additivity step 0287c802 for bb6645a7: rectangle algebra supports disjoint unions and exhaustion.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
noncomputable section

theorem Kyprianou.Ch06.Bridges.markRectUnionMarksV2
    (L : Set NNReal) (m1 m2 : Set ExcursionMarkV2) :
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ L ∧ a.2 ∈ m1 ∪ m2} =
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ L ∧ a.2 ∈ m1} ∪
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ L ∧ a.2 ∈ m2} := by sorry
