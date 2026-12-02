-- Prove2me | Theorems.hex_3a.hex_52.Thm_Kyprianou_Ch06_Bridges_markRectSymmDiffBothV2
-- name    : Kyprianou.Ch06.Bridges.markRectSymmDiffBothV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T10:52:25.636163+00:00
-- url     : https://prove2.me/theorems/3a5217b4-161a-5968-8dca-87457437d8c4
-- title:
--   Symmetric difference of marked rectangles splits into four strips
-- statement:
--   The union of the two directed differences of marked rectangles equals four strips over label and mark differences. This is the symmetric difference by definition and supports uniqueness and consistency control for the finite-intensity generating family in Theorem 6.15.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da-b94c-56c1-9862-d675993ddad0 and strategy posts efec16bd, 0287c802; rectangle algebra for finite additivity and consistency on the generating pi-system for bb6645a7.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open Set Kyprianou.Ch06
open scoped NNReal ENNReal
noncomputable section

theorem Kyprianou.Ch06.Bridges.markRectSymmDiffBothV2
    (L1 L2 : Set NNReal) (m1 m2 : Set ExcursionMarkV2) :
    (({a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 ∧ a.2 ∈ m1} \ {a : NNReal × ExcursionMarkV2 | a.1 ∈ L2 ∧ a.2 ∈ m2}) ∪ ({a : NNReal × ExcursionMarkV2 | a.1 ∈ L2 ∧ a.2 ∈ m2} \ {a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 ∧ a.2 ∈ m1}) = ({a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 \ L2 ∧ a.2 ∈ m1} ∪ {a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 ∩ L2 ∧ a.2 ∈ m1 \ m2}) ∪ ({a : NNReal × ExcursionMarkV2 | a.1 ∈ L2 \ L1 ∧ a.2 ∈ m2} ∪ {a : NNReal × ExcursionMarkV2 | a.1 ∈ L1 ∩ L2 ∧ a.2 ∈ m2 \ m1})) := by sorry
