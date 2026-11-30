-- Prove2me | Theorems.hex_25.hex_19.Thm_HansonWright_inner_randomVector_hasSubgaussianMGF_of_iIndepFun
-- name    : HansonWright.inner_randomVector_hasSubgaussianMGF_of_iIndepFun
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:36:55.119671+00:00
-- url     : https://prove2.me/theorems/2519be02-829b-52cc-9520-64339ff3d426
-- title:
--   Hanson Wright: inner random Vector has Subgaussian MGF of i Indep Fun
-- statement:
--   Fixed linear forms of an independent sub-Gaussian coordinate vector are sub-Gaussian.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L3078-L3119
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L3078-L3119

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

theorem HansonWright.inner_randomVector_hasSubgaussianMGF_of_iIndepFun {μ : Measure Ω}
    {n : ℕ} {X : Fin n → Ω → ℝ} {K : ℝ}
    (h_indep : iIndepFun X μ)
    (hX_subG : ∀ i, HasSubgaussianMGF (X i) ⟨K ^ 2, sq_nonneg K⟩ μ)
    (v : EuclideanSpace ℝ (Fin n)) :
    HasSubgaussianMGF (fun ω => inner ℝ v (randomVector X ω))
      ⟨K ^ 2 * ‖v‖ ^ 2, mul_nonneg (sq_nonneg K) (sq_nonneg ‖v‖)⟩ μ := by sorry
