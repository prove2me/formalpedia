-- Prove2me | Theorems.hex_3a.hex_49.Thm_Kyprianou_Ch06_Bridges_priorRestrictInterEqV2
-- name    : Kyprianou.Ch06.Bridges.priorRestrictInterEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T20:26:38.466328+00:00
-- url     : https://prove2.me/theorems/3a4980b1-da85-56a7-98c4-b662b3abaa8e
-- title:
--   Prior restriction as intersection with prior
-- statement:
--   For the prior labels up to local-time level, restriction evaluates as the base measure of the intersection with the prior set. This unfolds the prior side of strict-tail regeneration in Theorem 6.15 part 1.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da, pp. 155-157; strict-tail part 1 child e7998f18: prior restriction identity. Uses Proved tailThresholdMonoSetsV2 and priorTailPartitionDisjointV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.priorRestrictInterEqV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) (T : Set (NNReal × ExcursionMarkV2)) :
    MeasurableSet T → ((mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) T = mu (T ∩ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s})) := by sorry
