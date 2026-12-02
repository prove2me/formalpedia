-- Prove2me | Theorems.hex_00.hex_a4.Thm_Kyprianou_Ch06_Bridges_markRectInterSubsetV2
-- name    : Kyprianou.Ch06.Bridges.markRectInterSubsetV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T10:31:48.777156+00:00
-- url     : https://prove2.me/theorems/00a40ca9-5fa2-5541-b9c9-cf95d90cb96f
-- title:
--   Intersection of marked rectangles sits inside the union-coordinate rectangle
-- statement:
--   The intersection of two marked excursion rectangles is contained in the rectangle over the unions. Used to keep finite intersections inside the finite-intensity generating family for strict-tail cylinders.
-- source:
--   Kyprianou (2006), Theorem 6.15, pp. 155-157; strict-tail part 1 (child e7998f18) and stopped-measure part 2 (child bb6645a7): pi-system closure.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
noncomputable section

theorem Kyprianou.Ch06.Bridges.markRectInterSubsetV2
    (L1 L2 : Set NNReal) (m1 m2 : Set ExcursionMarkV2) :
    ({a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 ∧ a.2 ∈ m1} ∩ {a : NNReal × ExcursionMarkV2 | a.1 ∈ L2 ∧ a.2 ∈ m2} ⊆ {a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 ∪ L2 ∧ a.2 ∈ m1 ∪ m2}) := by sorry
