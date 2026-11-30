-- Prove2me | Theorems.hex_10.hex_63.Thm_HansonWright_hasSubgaussianMGF_finset_sum_const_mul_of_iIndepFun
-- name    : HansonWright.hasSubgaussianMGF_finset_sum_const_mul_of_iIndepFun
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:41:46.035139+00:00
-- url     : https://prove2.me/theorems/1063959e-4922-5201-a9eb-2cca7401eb1f
-- title:
--   Hanson Wright: has Subgaussian MGF finset sum const mul of i Indep Fun
-- statement:
--   A finite independent linear combination of sub-Gaussian variables is sub-Gaussian.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L3058-L3075
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/HansonWright.lean#L3058-L3075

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

theorem HansonWright.hasSubgaussianMGF_finset_sum_const_mul_of_iIndepFun {ι : Type*} {μ : Measure Ω}
    {X : ι → Ω → ℝ} (h_indep : iIndepFun X μ) {c : ι → ℝ≥0}
    {s : Finset ι} (h_subG : ∀ i ∈ s, HasSubgaussianMGF (X i) (c i) μ)
    (a : ι → ℝ) :
    HasSubgaussianMGF (fun ω => ∑ i ∈ s, a i * X i ω)
      (∑ i ∈ s, Real.toNNReal (a i ^ 2) * c i) μ := by sorry
