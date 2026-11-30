-- Prove2me | Theorems.hex_26.hex_e2.Thm_GaussianSobolevReal_integrable_phi_sq_add_const
-- name    : GaussianSobolevReal.integrable_phi_sq_add_const
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:20:59.618105+00:00
-- url     : https://prove2.me/theorems/26e258e5-a2fe-57c6-81c2-eddf0982cd44
-- title:
--   Gaussian Sobolev Real: integrable phi sq add const
-- statement:
--   φ(g²) + 1/e is integrable for compactly supported continuous g.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/OneDimGLSI.lean#L399-L406
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/OneDimGLSI.lean#L399-L406

import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Definitions.hex_19.hex_e5.Def_SLT_GaussianLSI_OneDimGLSICompSmo
import Definitions.hex_91.hex_39.Def_SLT_GaussianPoincare_TaylorBound
import Definitions.hex_83.hex_f2.Def_SLT_ConvergenceL1Subseq
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Definitions.hex_33.hex_bd.Def_SLT_GaussianLSI_OneDimGLSI
set_option autoImplicit false
open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal
open GaussianSobolevReal
open LogSobolev
noncomputable section
variable {μ : Measure ℝ}

theorem GaussianSobolevReal.integrable_phi_sq_add_const {g : ℝ → ℝ} (μ : Measure ℝ)
    [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasure μ]
    (hg_cont : Continuous g) (hg_supp : HasCompactSupport g) :
    Integrable (fun x => phi ((g x)^2) + 1 / Real.exp 1) μ := by sorry
