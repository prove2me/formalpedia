-- Prove2me | Theorems.hex_27.hex_b9.Thm_Kyprianou_Ch06_Bridges_tailRestrictEmptyEqV2
-- name    : Kyprianou.Ch06.Bridges.tailRestrictEmptyEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T21:32:45.783786+00:00
-- url     : https://prove2.me/theorems/27b9c3d5-021a-52ef-a560-1b03c2da459f
-- title:
--   Tail restrict of empty is zero
-- statement:
--   The tail restricted measure of the empty set is zero. Supports empty-mass side-conditions for strict-tail regeneration in Theorem 6.15 part 1.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da, pp. 155-157; strict-tail part 1 child e7998f18: tail restrict empty.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.tailRestrictEmptyEqV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) :
    ((mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}) ∅ = 0) := by sorry
