-- Prove2me | Theorems.hex_10.hex_ae.Thm_Kyprianou_Ch06_Bridges_tailRestrictInterEqV2
-- name    : Kyprianou.Ch06.Bridges.tailRestrictInterEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T21:49:26.036424+00:00
-- url     : https://prove2.me/theorems/10ae6aa3-7e4f-5186-ad79-a6beccd62837
-- title:
--   Tail restriction as intersection with tail
-- statement:
--   For the strict tail labels above local-time level, restriction evaluates as the base measure of the intersection with the tail set. This unfolds the tail side of strict-tail regeneration in Theorem 6.15 part 1.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da, pp. 155-157; strict-tail part 1 child e7998f18: tail restriction identity. Uses Proved tailThresholdMonoSetsV2 and priorTailPartitionDisjointV2.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.tailRestrictInterEqV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) (T : Set (NNReal × ExcursionMarkV2)) :
    MeasurableSet T → ((mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}) T = mu (T ∩ {a : NNReal × ExcursionMarkV2 | s < a.1})) := by sorry
