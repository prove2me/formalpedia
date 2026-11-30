-- Prove2me | Theorems.hex_0b.hex_76.Thm_HansonWright_integral_exp_inner_toEuclideanCLM_prod_stdGaussian_le
-- name    : HansonWright.integral_exp_inner_toEuclideanCLM_prod_stdGaussian_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:00:49.213393+00:00
-- url     : https://prove2.me/theorems/0b76f2dd-2a93-5e5a-97f9-78e64429f861
-- title:
--   Hanson Wright: integral exp inner to Euclidean CLM prod std Gaussian le
-- statement:
--   A Frobenius-scale bound for the exponential moment of a Gaussian bilinear form.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L2133-L2198
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L2133-L2198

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

theorem HansonWright.integral_exp_inner_toEuclideanCLM_prod_stdGaussian_le {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) {l : ℝ}
    (hsmall : (l ^ 2 / 2) * operatorNorm A ^ 2 * exp 1 ≤ 1 / 2) :
    ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        exp (l * inner ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) A p.1) p.2)
      ∂((stdGaussian (EuclideanSpace ℝ (Fin n))).prod
        (stdGaussian (EuclideanSpace ℝ (Fin n)))) ≤
      exp (exp 1 ^ 2 * l ^ 2 * frobeniusNorm A ^ 2) := by sorry
