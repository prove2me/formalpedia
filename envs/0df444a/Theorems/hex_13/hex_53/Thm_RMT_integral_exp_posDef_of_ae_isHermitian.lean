-- Prove2me | Theorems.hex_13.hex_53.Thm_RMT_integral_exp_posDef_of_ae_isHermitian
-- name    : RMT.integral_exp_posDef_of_ae_isHermitian
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:27:00.840948+00:00
-- url     : https://prove2.me/theorems/1353e08a-57fa-5fbd-a870-8c0e887a9139
-- title:
--   RMT: integral exp pos Def of ae is Hermitian
-- statement:
--   If `Z` is Hermitian a.e. and `exp Z` is integrable, then `E exp Z` is positive definite.
--   This supplies the positive-definite argument needed by the logarithm in HDP Lemma 5.4.9.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Lieb.lean#L174-L210
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/Lieb.lean#L174-L210

import Definitions.hex_36.hex_b1.Def_SLT_MatrixInfra_MatCalc
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
set_option autoImplicit false
open MeasureTheory
open scoped MatrixOrder Matrix.Norms.L2Operator
open scoped Topology
open NormedSpace
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
variable {n : Type*}
variable [Fintype n]
variable [DecidableEq n]

theorem RMT.integral_exp_posDef_of_ae_isHermitian
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → Matrix n n ℝ}
    (hZ_symm : ∀ᵐ ω ∂μ, (Z ω).IsHermitian)
    (hZ_exp_int : Integrable (fun ω => exp (Z ω)) μ) :
    (∫ ω, exp (Z ω) ∂μ).PosDef := by sorry
