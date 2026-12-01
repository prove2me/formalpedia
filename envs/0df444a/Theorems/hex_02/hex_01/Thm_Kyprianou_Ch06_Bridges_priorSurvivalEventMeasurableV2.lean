-- Prove2me | Theorems.hex_02.hex_01.Thm_Kyprianou_Ch06_Bridges_priorSurvivalEventMeasurableV2
-- name    : Kyprianou.Ch06.Bridges.priorSurvivalEventMeasurableV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T00:28:56.098527+00:00
-- url     : https://prove2.me/theorems/0201aae3-e816-513c-942c-5b11a46b87eb
-- title:
--   Prior survival event is measurable
-- statement:
--   Given measurable lifetime and configuration, the joint survival-plus-prior event for a measurable prior set is measurable. Small piece for Theorem 6.15 stopped-regenerative characterisation.
-- source:
--   Parent bb6645a7 stopped-regenerative characterisation (Theorem 6.15 part 2), mission M18. Measurability of the prior survival event from measurable lifetime and prior restriction.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.priorSurvivalEventMeasurableV2
    {Omega : Type} [MeasurableSpace Omega]
    (life : Omega → WithTop NNReal) (hLife : Measurable life)
    (config : Omega → Measure (NNReal × ExcursionMarkV2)) (hConfig : Measurable config)
    (s : NNReal) (A : Set (Measure (NNReal × ExcursionMarkV2))) (hA : MeasurableSet A) :
    MeasurableSet {w : Omega | (s : WithTop NNReal) < life w ∧ (config w).restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s} ∈ A} := by sorry
