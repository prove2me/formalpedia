-- Prove2me | Theorems.hex_2a.hex_dd.Thm_HansonWright_trace_adjoint_comp_toEuclideanCLM_eq_frobeniusNormSq
-- name    : HansonWright.trace_adjoint_comp_toEuclideanCLM_eq_frobeniusNormSq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:38:00.785685+00:00
-- url     : https://prove2.me/theorems/2add1c44-79b3-5987-993e-493822eef7f2
-- title:
--   Hanson Wright: trace adjoint comp to Euclidean CLM eq frobenius Norm Sq
-- statement:
--   The Hanson Wright construction uses the trace adjoint comp to Euclidean CLM eq frobenius Norm Sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L1593-L1624
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L1593-L1624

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

theorem HansonWright.trace_adjoint_comp_toEuclideanCLM_eq_frobeniusNormSq {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) :
    (LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)))
      ((ContinuousLinearMap.adjoint (Matrix.toEuclideanCLM (𝕜 := ℝ) A) ∘L
        Matrix.toEuclideanCLM (𝕜 := ℝ) A).toLinearMap) = frobeniusNormSq A := by sorry
