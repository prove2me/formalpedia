-- Prove2me | Theorems.hex_12.hex_d9.Thm_GrothendieckBessel_continuous_probability_integral_complex
-- name    : GrothendieckBessel.continuous_probability_integral_complex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:37:34.944959+00:00
-- url     : https://prove2.me/theorems/12d9e0e9-c8de-57b7-a111-00a2b620b995
-- title:
--   Grothendieck Bessel: continuous probability integral complex
-- statement:
--   Complex-valued weak-continuity of integration of a bounded continuous test function.
--
--   Source: https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/ProbabilityMoments.lean#L77-L84
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/ProbabilityMoments.lean#L77-L84

import Definitions.hex_35.hex_60.Def_Lean_Code_FiniteBlackBox
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Measure.Prokhorov
import Definitions.hex_65.hex_af.Def_Lean_Code_ProbabilityMoments
set_option autoImplicit true
noncomputable section
open MeasureTheory Set Filter Topology
open scoped BigOperators ComplexConjugate ENNReal BoundedContinuousFunction
open GrothendieckBessel

theorem GrothendieckBessel.continuous_probability_integral_complex
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (f : X →ᵇ ℂ) :
    Continuous fun μ : ProbabilityMeasure X => ∫ x, f x ∂(μ : Measure X) := by sorry
