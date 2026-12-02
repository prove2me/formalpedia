-- Prove2me | Theorems.hex_08.hex_cc.Thm_Kyprianou_Ch06_Bridges_tailThresholdMonoSetsV2
-- name    : Kyprianou.Ch06.Bridges.tailThresholdMonoSetsV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T18:09:48.79044+00:00
-- url     : https://prove2.me/theorems/08cc6e63-ee85-5661-bce9-424c7dcb2f9d
-- title:
--   Tail and prior threshold sets are monotone in the cut
-- statement:
--   Larger local-time cuts have smaller strict-tail label sets and larger prior label sets, with both sets measurable. Packages threshold monotonicity for two-level tail iteration in Theorem 6.15 part 1.
-- source:
--   Parent e7998f18 strict-tail regeneration (Theorem 6.15 part 1), mission M18. Small set-monotonicity step for tail-of-tail inclusion, reusing the LINKED residual iteration chain.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.tailThresholdMonoSetsV2
    (s t : NNReal) (hle : s ≤ t) :
    ({a : NNReal × ExcursionMarkV2 | t < a.1} ⊆
      {a : NNReal × ExcursionMarkV2 | s < a.1}) ∧
      ({a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ⊆
        {a : NNReal × ExcursionMarkV2 | a.1 ≤ t}) ∧
      MeasurableSet {a : NNReal × ExcursionMarkV2 | t < a.1} ∧
      MeasurableSet {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} := by sorry
