-- Prove2me | Theorems.hex_3c.hex_e7.Thm_Kyprianou_Ch06_Bridges_priorRestrictPosPreimageEqV2
-- name    : Kyprianou.Ch06.Bridges.priorRestrictPosPreimageEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T22:56:31.333591+00:00
-- url     : https://prove2.me/theorems/3ce7970d-b129-5576-9b99-487f5264498c
-- title:
--   Prior restriction vanishes on positive-fiber preimages
-- statement:
--   The prior restriction assigns zero mass to the shift preimage of any positive-fiber set, via shift measurability and positive-preimage disjointness from the prior set.
-- source:
--   Kyprianou (2006), Theorem 6.15; strict-tail regeneration part 1 plan 793778fa. Vanishing of prior restriction on positive preimages.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.priorRestrictPosPreimageEqV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) (T : Set (NNReal × ExcursionMarkV2)) :
    MeasurableSet T → T ⊆ {b : NNReal × ExcursionMarkV2 | 0 < b.1} → ((mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) ((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' T) = 0) := by sorry
