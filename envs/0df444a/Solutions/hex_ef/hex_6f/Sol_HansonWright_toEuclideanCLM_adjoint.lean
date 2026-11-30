-- Prove2me | solution 1 for HansonWright.toEuclideanCLM_adjoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:37:52.321275+00:00
-- url     : https://prove2.me/submissions/5703afa9-fcee-457c-92c0-921d0c3c9e12

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal
noncomputable section
open HansonWright
variable {Ω : Type*} [MeasurableSpace Ω]
namespace HansonWright
theorem _root_.solution {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ContinuousLinearMap.adjoint (Matrix.toEuclideanCLM (𝕜 := ℝ) A) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) A.conjTranspose := by
  rw [show Matrix.toEuclideanCLM (𝕜 := ℝ) A =
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A) by rfl]
  rw [← LinearMap.adjoint_toContinuousLinearMap]
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  rfl
end HansonWright
