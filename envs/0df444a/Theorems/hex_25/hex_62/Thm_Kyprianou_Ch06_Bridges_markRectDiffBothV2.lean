-- Prove2me | Theorems.hex_25.hex_62.Thm_Kyprianou_Ch06_Bridges_markRectDiffBothV2
-- name    : Kyprianou.Ch06.Bridges.markRectDiffBothV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T10:40:31.234914+00:00
-- url     : https://prove2.me/theorems/2562c93c-b10c-574e-96bf-0e2651c1e154
-- title:
--   Difference of marked rectangles splits over label and mark differences
-- statement:
--   The difference of two marked rectangles equals the union of the label-difference strip and the mark-difference strip over the overlapping labels. Supports finite additivity for the generating pi-system.
-- source:
--   Kyprianou (2006), Theorem 6.15, pp. 155-157; stopped-measure part 2 (child bb6645a7): difference decomposition.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
noncomputable section

theorem Kyprianou.Ch06.Bridges.markRectDiffBothV2
    (L1 L2 : Set NNReal) (m1 m2 : Set ExcursionMarkV2) :
    ({a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 ∧ a.2 ∈ m1} \ {a : NNReal × ExcursionMarkV2 | a.1 ∈ L2 ∧ a.2 ∈ m2} = {a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 \ L2 ∧ a.2 ∈ m1} ∪ {a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 ∩ L2 ∧ a.2 ∈ m1 \ m2}) := by sorry
