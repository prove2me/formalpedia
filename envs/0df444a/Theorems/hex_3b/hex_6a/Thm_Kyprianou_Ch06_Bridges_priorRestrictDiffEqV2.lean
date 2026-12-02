-- Prove2me | Theorems.hex_3b.hex_6a.Thm_Kyprianou_Ch06_Bridges_priorRestrictDiffEqV2
-- name    : Kyprianou.Ch06.Bridges.priorRestrictDiffEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T21:59:23.828749+00:00
-- url     : https://prove2.me/theorems/3b6a4a4f-b9c5-5d1c-aad0-92b6bf52a23e
-- title:
--   Prior restriction of diff as intersection
-- statement:
--   For the prior labels up to local-time level, restriction of a set difference evaluates as the base measure of the difference intersected with the prior set. Supports disjoint-subtraction side-conditions for strict-tail regeneration in Theorem 6.15 part 1.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da, pp. 155-157; strict-tail part 1 child e7998f18: prior restriction diff identity.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.priorRestrictDiffEqV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) (A B : Set (NNReal × ExcursionMarkV2)) :
    MeasurableSet A → MeasurableSet B → ((mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) (A \ B) = mu ((A \ B) ∩ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s})) := by sorry
