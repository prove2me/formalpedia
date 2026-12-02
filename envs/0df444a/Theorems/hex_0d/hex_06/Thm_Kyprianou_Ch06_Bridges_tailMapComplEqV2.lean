-- Prove2me | Theorems.hex_0d.hex_06.Thm_Kyprianou_Ch06_Bridges_tailMapComplEqV2
-- name    : Kyprianou.Ch06.Bridges.tailMapComplEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T20:51:35.100739+00:00
-- url     : https://prove2.me/theorems/0d06ccfc-1947-5d5f-b0ad-6fe179de87a4
-- title:
--   Tail map complement as joint intersection
-- statement:
--   For the tail-mapped excursion measure at level s, the tail measure of a complement equals the base measure of the shifted preimage intersected with the tail set. Supports complement algebra for strict-tail regeneration in Theorem 6.15 part 1.
-- source:
--   Kyprianou (2006), Theorem 6.15 proof plan 0398e7da, pp. 155-157; strict-tail part 1 child e7998f18: tail complement form.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.tailMapComplEqV2
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) (S : Set (NNReal × ExcursionMarkV2)) :
    MeasurableSet S → ((((mu.restrict {a : NNReal × ExcursionMarkV2 | s < a.1}).map (fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)))) (Sᶜ)) = mu (((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' (Sᶜ)) ∩ {a : NNReal × ExcursionMarkV2 | s < a.1}) := by sorry
