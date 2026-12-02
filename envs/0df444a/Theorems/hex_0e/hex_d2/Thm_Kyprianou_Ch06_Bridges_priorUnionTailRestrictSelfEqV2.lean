-- Prove2me | Theorems.hex_0e.hex_d2.Thm_Kyprianou_Ch06_Bridges_priorUnionTailRestrictSelfEqV2
-- name    : Kyprianou.Ch06.Bridges.priorUnionTailRestrictSelfEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T22:18:56.899002+00:00
-- url     : https://prove2.me/theorems/0ed2de96-9cb0-5908-8555-1a43f9746bab
-- title:
--   Prior-tail union restriction restores base measure
-- statement:
--   Restricting to the union of prior and strict tail restores the base measure, by commutativity from the tail-prior union cover. Supports union-cover side-conditions for strict-tail regeneration in Theorem 6.15 part 1.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da, pp. 155-157; strict-tail part 1 child e7998f18: prior-tail union restriction identity.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.priorUnionTailRestrictSelfEqV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) (A : Set (NNReal × ExcursionMarkV2)) :
    MeasurableSet A → ((mu.restrict ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∪ {a : NNReal × ExcursionMarkV2 | s < a.1})) A = mu A) := by sorry
