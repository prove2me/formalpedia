-- Prove2me | Theorems.hex_43.hex_0e.Thm_Kyprianou_Ch10_Bridges_levy_reciprocal_past_measurable
-- name    : Kyprianou.Ch10.Bridges.levy_reciprocal_past_measurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T21:06:04.530861+00:00
-- url     : https://prove2.me/theorems/430e93ed-041c-5b5d-b38f-17dca60fd7bd
-- title:
--   A reciprocal occupation clock is measurable in the observed history
-- statement:
--   Clamp the dyadic sampling times at the observation horizon, pass to the right-continuous limit, and integrate only up to that horizon.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Prod

set_option autoImplicit false
set_option maxHeartbeats 550000
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast)

theorem Kyprianou.Ch10.Bridges.levy_reciprocal_past_measurable
    {Ω : Type*} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω)
    (hX : Levy.HasLevyLaw X) (r s : Time) (hs : s ≤ r) :
    @Measurable Ω Mass (levyNaturalPast X r) inferInstance
      (fun w => Clock.reciprocal X.path w s) := by sorry
