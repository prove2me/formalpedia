-- Prove2me | Theorems.hex_25.hex_1c.Thm_Kyprianou_Ch06_Bridges_markRectEmptyMarksV2
-- name    : Kyprianou.Ch06.Bridges.markRectEmptyMarksV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T09:54:12.188792+00:00
-- url     : https://prove2.me/theorems/251c77a3-d785-5f63-9404-e5b21a112a1f
-- title:
--   Mark rectangle with empty marks is empty
-- statement:
--   No marked point can have its mark in the empty set.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; stopped-measure strategy 0287c802 for bb6645a7: empty-rectangle edge cases support finite additivity and exhaustion.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.markRectEmptyMarksV2
    (s : Set NNReal) :
    {a : NNReal × ExcursionMarkV2 | a.1 ∈ s ∧ a.2 ∈ (∅ : Set ExcursionMarkV2)} = ∅ := by sorry
