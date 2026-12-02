-- Prove2me | Theorems.hex_04.hex_ab.Thm_Kyprianou_Ch06_Bridges_priorMapInterEqV2
-- name    : Kyprianou.Ch06.Bridges.priorMapInterEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T20:46:21.696492+00:00
-- url     : https://prove2.me/theorems/04ab2781-886b-5e76-a8ba-e25e4620da58
-- title:
--   Prior restriction inter as joint intersection
-- statement:
--   For the prior restriction at level s, the prior measure of an intersection equals the base measure of the intersection with the prior set. Supports prior-tail partition for Theorem 6.15 part 1.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da, pp. 155-157; strict-tail part 1 child e7998f18: prior inter form.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.priorMapInterEqV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) (S T : Set (NNReal × ExcursionMarkV2)) :
    MeasurableSet S → MeasurableSet T → ((mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) (S ∩ T) = mu ((S ∩ T) ∩ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s})) := by sorry
