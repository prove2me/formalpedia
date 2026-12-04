-- Prove2me | Theorems.hex_04.hex_2f.Thm_finiteOccupancyLawDeterminedByJointVoidsV9
-- name    : finiteOccupancyLawDeterminedByJointVoidsV9
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T10:30:20.313319+00:00
-- url     : https://prove2.me/theorems/042f64f7-77ee-5b5e-bb1f-1594180280bc
-- title:
--   Joint void tests determine the finite cell-occupancy law
-- statement:
--   The joint law of a finite binary occupancy pattern is determined by the probabilities that each subset of cells is empty.
-- source:
--   Kyprianou Chapter 6, Theorem 6.15, marked regeneration

import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Constructions.Pi
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem finiteOccupancyLawDeterminedByJointVoidsV9
    {Ω Ω' I : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [Finite I]
    (P : Measure Ω) (Q : Measure Ω') [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (f : Ω → I → Bool) (g : Ω' → I → Bool)
    (hf : Measurable f) (hg : Measurable g)
    (hVoid : ∀ S : Finset I,
      P {w | ∀ i ∈ S, f w i = false} = Q {w | ∀ i ∈ S, g w i = false}) :
    Measure.map f P = Measure.map g Q := by sorry
