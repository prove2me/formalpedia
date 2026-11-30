-- Prove2me | Theorems.hex_17.hex_71.Thm_GaussianLSI_deriv_sliceFunction_eq_partialDeriv
-- name    : GaussianLSI.deriv_sliceFunction_eq_partialDeriv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:21:46.394138+00:00
-- url     : https://prove2.me/theorems/1771f7bc-04a2-5d5b-8d19-e025f5a08238
-- title:
--   Gaussian LSI: deriv slice Function eq partial Deriv
-- statement:
--   Derivative of slice equals partial derivative at updated point.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/TensorizedGLSI.lean#L73-L94
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/TensorizedGLSI.lean#L73-L94

import Definitions.hex_33.hex_bd.Def_SLT_GaussianLSI_OneDimGLSI
import Definitions.hex_39.hex_f3.Def_SLT_GaussianLSI_SubAddEnt_Subadditivity
import Definitions.hex_93.hex_04.Def_SLT_GaussianMeasure
import Definitions.hex_5b.hex_55.Def_SLT_EfronStein
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Definitions.hex_ab.hex_83.Def_SLT_GaussianLSI_TensorizedGLSI
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped BigOperators ENNReal
open GaussianLSI

theorem GaussianLSI.deriv_sliceFunction_eq_partialDeriv {n : ℕ} (i : Fin n) (g : (Fin n → ℝ) → ℝ)
    (hg_diff : Differentiable ℝ g) (x : Fin n → ℝ) (y : ℝ) :
    deriv (sliceFunction i g x) y = partialDeriv i g (Function.update x i y) := by sorry
