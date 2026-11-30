-- Prove2me | Theorems.hex_23.hex_01.Thm_GaussianSobolevReal_tendsto_eLpNorm_sq_sub_of_tendsto_L2
-- name    : GaussianSobolevReal.tendsto_eLpNorm_sq_sub_of_tendsto_L2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:20:53.942043+00:00
-- url     : https://prove2.me/theorems/2301f5bd-b509-538c-b224-d74ab01fc63f
-- title:
--   Gaussian Sobolev Real: tendsto e Lp Norm sq sub of tendsto L2
-- statement:
--   L² convergence implies L¹ convergence of squares via Hölder.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/OneDimGLSI.lean#L132-L247
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/OneDimGLSI.lean#L132-L247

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

theorem GaussianSobolevReal.tendsto_eLpNorm_sq_sub_of_tendsto_L2
    (f : ℝ → ℝ) (g : ℕ → ℝ → ℝ) (μ : Measure ℝ)
    (hf_cont : Continuous f) (hg_cont : ∀ k, Continuous (g k))
    (hf_mem : MemLp f 2 μ)
    (h_tend : Tendsto (fun k => eLpNorm (f - g k) 2 μ) atTop (nhds 0)) :
    Tendsto (fun k => eLpNorm (fun x => (g k x)^2 - (f x)^2) (1 : ENNReal) μ) atTop (nhds 0) := by sorry
