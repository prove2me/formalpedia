-- Prove2me | Theorems.hex_42.hex_4f.Thm_GaussianSobolevReal_tendsto_eLpNorm_fderiv_sub_of_sobolev
-- name    : GaussianSobolevReal.tendsto_eLpNorm_fderiv_sub_of_sobolev
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:20:54.006841+00:00
-- url     : https://prove2.me/theorems/424ff517-f582-547a-bcb7-b79036bfd700
-- title:
--   Gaussian Sobolev Real: tendsto e Lp Norm fderiv sub of sobolev
-- statement:
--   Sobolev convergence implies L² convergence of gradients.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/OneDimGLSI.lean#L250-L289
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/OneDimGLSI.lean#L250-L289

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

theorem GaussianSobolevReal.tendsto_eLpNorm_fderiv_sub_of_sobolev (f : ℝ → ℝ) (g : ℕ → ℝ → ℝ) (μ : Measure ℝ)
    (hf_diff : Differentiable ℝ f) (hg_diff : ∀ k, Differentiable ℝ (g k))
    (h_tend : Tendsto (fun k => GaussianSobolevNormSqReal (f - g k) μ) atTop (nhds 0)) :
    Tendsto (fun k => eLpNorm (fun x => ‖fderiv ℝ f x - fderiv ℝ (g k) x‖) 2 μ)
      atTop (nhds 0) := by sorry
