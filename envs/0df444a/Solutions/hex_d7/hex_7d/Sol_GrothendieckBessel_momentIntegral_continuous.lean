-- Prove2me | solution 1 for GrothendieckBessel.momentIntegral_continuous
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:21:20.007216+00:00
-- url     : https://prove2.me/submissions/1d6c1a8e-1041-4458-bf05-5d0693a8cdfa

import Definitions.hex_35.hex_60.Def_Lean_Code_FiniteBlackBox
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
import Mathlib.MeasureTheory.Measure.Prokhorov
import Definitions.hex_65.hex_af.Def_Lean_Code_ProbabilityMoments
import Theorems.hex_12.hex_d9.Thm_GrothendieckBessel_continuous_probability_integral_complex

set_option autoImplicit true
noncomputable section
open MeasureTheory Set Filter Topology
open scoped BigOperators ComplexConjugate ENNReal BoundedContinuousFunction
open GrothendieckBessel
namespace GrothendieckBessel
theorem _root_.solution
    {J : Type*} [Countable J] (j k : J) :
    Continuous fun μ : ProbabilityMeasure (ClosedComplexUnitDiskProduct J) =>
      ∫ x, diskMomentBCF j k x ∂(μ : Measure (ClosedComplexUnitDiskProduct J)) := by
  exact continuous_probability_integral_complex (diskMomentBCF j k)
end GrothendieckBessel
