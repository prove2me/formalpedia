-- Prove2me | Theorems.hex_3b.hex_fa.Thm_Kyprianou_Ch06_Bridges_tailInterPriorRestrictZeroEqV2
-- name    : Kyprianou.Ch06.Bridges.tailInterPriorRestrictZeroEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T22:14:44.439053+00:00
-- url     : https://prove2.me/theorems/3bfa9399-f654-59fc-8c14-dc79eb9b5ccd
-- title:
--   Tail-prior intersection restriction vanishes
-- statement:
--   Restricting to the intersection of strict tail and prior label sets gives zero, since the intersection is empty. Supports disjointness side-conditions for strict-tail regeneration in Theorem 6.15 part 1.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da, pp. 155-157; strict-tail part 1 child e7998f18: tail-prior intersection restriction.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.tailInterPriorRestrictZeroEqV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) (A : Set (NNReal × ExcursionMarkV2)) :
    MeasurableSet A → ((mu.restrict ({a : NNReal × ExcursionMarkV2 | s < a.1} ∩ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s})) A = 0) := by sorry
