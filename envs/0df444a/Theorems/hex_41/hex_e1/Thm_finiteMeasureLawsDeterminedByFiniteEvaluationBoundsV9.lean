-- Prove2me | Theorems.hex_41.hex_e1.Thm_finiteMeasureLawsDeterminedByFiniteEvaluationBoundsV9
-- name    : finiteMeasureLawsDeterminedByFiniteEvaluationBoundsV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T11:22:21.104221+00:00
-- url     : https://prove2.me/theorems/41e19077-cec3-5c7b-a000-ef0999ecde15
-- title:
--   Finite joint evaluation bounds determine the law of a random measure
-- statement:
--   Two finite measures on the measurable space of measures agree if they agree on every finite conjunction of evaluation upper-bound events.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem finiteMeasureLawsDeterminedByFiniteEvaluationBoundsV9
    {E : Type} [MeasurableSpace E] (P Q : Measure (Measure E)) [IsFiniteMeasure P]
    (hEq : ∀ F : Finset ({s : Set E // MeasurableSet s} × ENNReal),
      P {μ | ∀ i ∈ F, μ i.1.val ≤ i.2} =
      Q {μ | ∀ i ∈ F, μ i.1.val ≤ i.2}) : P = Q := by sorry
