-- Prove2me | solution 1 for GaussianPoincare.sq_aPlusMinus_eq_sq_shifted_ae
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:25:19.911366+00:00
-- url     : https://prove2.me/submissions/4c2fc948-159c-4de5-864d-f587db27e7c5

import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound
import Definitions.hex_f6.hex_66.Def_SLT_GaussianPoincare_LevyContinuity
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Definitions.hex_42.hex_db.Def_SLT_GaussianPoincare_Limit
import Theorems.hex_02.hex_41.Thm_GaussianPoincare_sq_aPlusMinus_eq_sq_shifted
import Theorems.hex_f2.hex_ba.Thm_EfronSteinApp_coord_values_ae


set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set Function Topology Complex
open scoped ENNReal Topology BoundedContinuousFunction
open GaussianPoincare
open EfronSteinApp RademacherApprox TaylorBound
namespace GaussianPoincare
theorem _root_.solution (n : ℕ) [NeZero n] {f : ℝ → ℝ} :
    ∀ᵐ x ∂(rademacherProductMeasure n),
    (f (aPlusProd n 0 x) - f (aMinusProd n 0 x))^2 =
    (f (rademacherSumProd n x) - f (rademacherSumShifted n 0 x))^2 := by
  filter_upwards [coord_values_ae n 0] with x hx
  exact sq_aPlusMinus_eq_sq_shifted n x hx
end GaussianPoincare
