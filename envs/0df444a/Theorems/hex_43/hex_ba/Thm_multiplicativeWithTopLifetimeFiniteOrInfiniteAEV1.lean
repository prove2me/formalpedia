-- Prove2me | Theorems.hex_43.hex_ba.Thm_multiplicativeWithTopLifetimeFiniteOrInfiniteAEV1
-- name    : multiplicativeWithTopLifetimeFiniteOrInfiniteAEV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T22:39:22.652248+00:00
-- url     : https://prove2.me/theorems/43ba9a28-d03d-5d8f-beff-fb908eb29549
-- title:
--   Multiplicative survival rules out a mixed finite and infinite lifetime
-- statement:
--   For a WithTop nonnegative lifetime with multiplicative deterministic survival probabilities, either it is infinite almost surely or it is finite almost surely.
-- source:
--   Kyprianou (2006), Chapter 7, Exercise 7.5

import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas
open MeasureTheory Filter Set ProbabilityTheory
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem multiplicativeWithTopLifetimeFiniteOrInfiniteAEV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : Ω → WithTop NNReal) (hD : Measurable D)
    (hMul : ∀ s t : NNReal,
      P {w | ((s+t:NNReal):WithTop NNReal) < D w} =
        P {w | (s:WithTop NNReal) < D w} * P {w | (t:WithTop NNReal) < D w}) :
    (∀ᵐ w ∂P, D w = ⊤) ∨ (∀ᵐ w ∂P, D w ≠ ⊤) := by sorry
