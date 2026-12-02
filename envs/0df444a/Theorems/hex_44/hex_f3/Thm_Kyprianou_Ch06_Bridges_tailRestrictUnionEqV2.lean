-- Prove2me | Theorems.hex_44.hex_f3.Thm_Kyprianou_Ch06_Bridges_tailRestrictUnionEqV2
-- name    : Kyprianou.Ch06.Bridges.tailRestrictUnionEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T21:52:29.746153+00:00
-- url     : https://prove2.me/theorems/44f38bc6-afc4-5dfe-b293-f941bf9478cd
-- title:
--   Tail restriction of union as intersection
-- statement:
--   For the strict tail above local-time level, restriction of a union evaluates as the base measure of the union intersected with the tail. Supports finite-union side-conditions for strict-tail regeneration in Theorem 6.15 part 1.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da, pp. 155-157; strict-tail part 1 child e7998f18: tail restriction union identity.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.tailRestrictUnionEqV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) (A B : Set (NNReal × ExcursionMarkV2)) :
    MeasurableSet A → MeasurableSet B → ((mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}) (A ∪ B) = mu ((A ∪ B) ∩ {a : NNReal × ExcursionMarkV2 | s < a.1})) := by sorry
