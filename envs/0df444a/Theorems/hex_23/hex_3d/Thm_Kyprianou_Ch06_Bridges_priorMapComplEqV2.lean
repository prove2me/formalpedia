-- Prove2me | Theorems.hex_23.hex_3d.Thm_Kyprianou_Ch06_Bridges_priorMapComplEqV2
-- name    : Kyprianou.Ch06.Bridges.priorMapComplEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T20:49:30.989297+00:00
-- url     : https://prove2.me/theorems/233de978-eefe-51ff-8d21-ea3bdb47b49d
-- title:
--   Prior restriction complement as joint intersection
-- statement:
--   For the prior restriction at level s, the prior measure of a complement equals the base measure of the complement intersected with the prior set. Supports complement algebra for strict-tail regeneration in Theorem 6.15 part 1.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da, pp. 155-157; strict-tail part 1 child e7998f18: prior complement form.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.priorMapComplEqV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) (S : Set (NNReal × ExcursionMarkV2)) :
    MeasurableSet S → ((mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) (Sᶜ) = mu (Sᶜ ∩ {a : NNReal × ExcursionMarkV2 | a.1 ≤ s})) := by sorry
