-- Prove2me | solution 1 for GaussianPoincare.aPlusProd_aMinusProd_eq_when_eps_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:13:45.736774+00:00
-- url     : https://prove2.me/submissions/941f6bfb-c517-46b6-9934-914835936b46

import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound
import Definitions.hex_f6.hex_66.Def_SLT_GaussianPoincare_LevyContinuity
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Definitions.hex_42.hex_db.Def_SLT_GaussianPoincare_Limit

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set Function Topology Complex
open scoped ENNReal Topology BoundedContinuousFunction
open GaussianPoincare
open EfronSteinApp RademacherApprox TaylorBound
namespace GaussianPoincare
theorem _root_.solution (n : ℕ) [NeZero n] (x : RademacherSpace n)
    (hx : x 0 = -1) :
    aPlusProd n 0 x = rademacherSumShifted n 0 x ∧
    aMinusProd n 0 x = rademacherSumProd n x := by
  constructor
  · -- aPlusProd = Sₙ + (1-(-1))/√n = Sₙ + 2/√n
    -- rademacherSumShifted = Sₙ - 2*(-1)/√n = Sₙ + 2/√n
    unfold aPlusProd rademacherSumShifted; simp [hx]; ring
  · unfold aMinusProd; simp [hx]
end GaussianPoincare
