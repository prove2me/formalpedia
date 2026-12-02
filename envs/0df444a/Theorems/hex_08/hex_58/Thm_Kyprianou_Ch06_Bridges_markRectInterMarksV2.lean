-- Prove2me | Theorems.hex_08.hex_58.Thm_Kyprianou_Ch06_Bridges_markRectInterMarksV2
-- name    : Kyprianou.Ch06.Bridges.markRectInterMarksV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T10:01:13.720754+00:00
-- url     : https://prove2.me/theorems/08584e1a-81ae-536a-b24f-b2560ee859c1
-- title:
--   Marked rectangle splits over intersection of mark sets
-- statement:
--   A marked rectangle over an intersection of mark sets is the intersection of the two marked rectangles.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; pi-system step 0287c802 for bb6645a7: rectangle algebra supports intersections for the generating family.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
noncomputable section

theorem Kyprianou.Ch06.Bridges.markRectInterMarksV2
    (L : Set NNReal) (m1 m2 : Set ExcursionMarkV2) :
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ L ∧ a.2 ∈ m1 ∩ m2} =
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ L ∧ a.2 ∈ m1} ∩
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ L ∧ a.2 ∈ m2} := by sorry
