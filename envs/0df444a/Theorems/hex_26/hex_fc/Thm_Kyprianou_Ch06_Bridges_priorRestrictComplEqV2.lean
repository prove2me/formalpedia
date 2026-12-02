-- Prove2me | Theorems.hex_26.hex_fc.Thm_Kyprianou_Ch06_Bridges_priorRestrictComplEqV2
-- name    : Kyprianou.Ch06.Bridges.priorRestrictComplEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T22:05:00.94945+00:00
-- url     : https://prove2.me/theorems/26fc8f99-f45d-5e5d-8021-c518de19ae04
-- title:
--   Prior restriction of complement as intersection
-- statement:
--   For the prior labels up to local-time level, restriction of a complement evaluates as the base measure of the complement intersected with the prior set. Supports complement side-conditions for strict-tail regeneration in Theorem 6.15 part 1.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da, pp. 155-157; strict-tail part 1 child e7998f18: prior restriction complement identity.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.priorRestrictComplEqV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) (A : Set (NNReal × ExcursionMarkV2)) :
    MeasurableSet A → ((mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) Aᶜ = mu (Aᶜ ∩ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s})) := by sorry
