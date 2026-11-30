-- Prove2me | Theorems.hex_41.hex_9a.Thm_GaussianSobolev_eLpNorm_tendsto_zero_of_tendstoUniformly_general
-- name    : GaussianSobolev.eLpNorm_tendsto_zero_of_tendstoUniformly_general
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:34:32.461245+00:00
-- url     : https://prove2.me/theorems/419aa4b8-11e5-5af5-9f2c-ee278dce23c4
-- title:
--   Gaussian Sobolev: e Lp Norm tendsto zero of tendsto Uniformly general
-- statement:
--   General version: for ANY measure μ with μ s < ⊤, uniform convergence implies L² convergence.
--       This is essential for transferring L² convergence from Lebesgue to Gaussian measure.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Mollification.lean#L485-L567
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Mollification.lean#L485-L567

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology Convolution Pointwise
open GaussianSobolev
variable {n : ℕ}

theorem GaussianSobolev.eLpNorm_tendsto_zero_of_tendstoUniformly_general {n : ℕ} {μ : Measure (E n)}
    {f : ℕ → E n → ℝ} {g : E n → ℝ}
    {s : Set (E n)} (hμ : μ s < ⊤)
    (hf_zero : ∀ i x, x ∉ s → f i x = 0) (hg_zero : ∀ x, x ∉ s → g x = 0)
    (h_unif : TendstoUniformly f g Filter.atTop) :
    Filter.Tendsto (fun i => eLpNorm (f i - g) 2 μ) Filter.atTop (nhds 0) := by sorry
