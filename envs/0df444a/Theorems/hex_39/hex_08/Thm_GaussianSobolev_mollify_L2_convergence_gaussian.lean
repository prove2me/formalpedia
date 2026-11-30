-- Prove2me | Theorems.hex_39.hex_08.Thm_GaussianSobolev_mollify_L2_convergence_gaussian
-- name    : GaussianSobolev.mollify_L2_convergence_gaussian
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:34:45.935883+00:00
-- url     : https://prove2.me/theorems/39081535-2e7e-5828-b096-8758e3150e0f
-- title:
--   Gaussian Sobolev: mollify L2 convergence gaussian
-- statement:
--   Mollification convergence in Gaussian L²: For differentiable compactly supported functions,
--       mollification converges in L²(γ).
--
--       **Key insight**: Differentiability implies continuity, so we can use
--       `mollify_L2_convergence_gaussian_continuous` which only needs continuity.
--       The proof uses uniform convergence on compact sets + finite Gaussian measure,
--       avoiding the need for measure comparison constants.
--
--       Note: The L² and gradient hypotheses are kept for compatibility but aren't
--       needed for the proof (they would be needed for a rate-of-convergence bound).
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Mollification.lean#L954-L961
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Mollification.lean#L954-L961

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

theorem GaussianSobolev.mollify_L2_convergence_gaussian {n : ℕ} {g : E n → ℝ} {R : ℝ} (hR : 0 < R)
    (hg_supp : tsupport g ⊆ Metric.closedBall 0 (2 * R))
    (_hg : MemLp g 2 (stdGaussianE n)) (hg_diff : Differentiable ℝ g)
    (_hg_grad : MemLp (fun x => fderiv ℝ g x) 2 (stdGaussianE n)) :
    Filter.Tendsto (fun ε => eLpNorm (mollify ε g - g) 2 (stdGaussianE n))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by sorry
