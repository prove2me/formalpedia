-- Prove2me | Theorems.hex_36.hex_da.Thm_GaussianSobolev_mollify_L2_convergence_gaussian_continuous
-- name    : GaussianSobolev.mollify_L2_convergence_gaussian_continuous
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:15:04.708438+00:00
-- url     : https://prove2.me/theorems/36da9490-8493-5ce5-a0e1-ff81662f0eec
-- title:
--   Gaussian Sobolev: mollify L2 convergence gaussian continuous
-- statement:
--   For any probability measure μ, mollification of continuous compactly supported
--       functions converges in L²(μ). Since stdGaussianE is a probability measure,
--       μ s ≤ 1 < ⊤ for any set s, so we can use uniform convergence.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Mollification.lean#L746-L942
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Mollification.lean#L746-L942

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
set_option maxHeartbeats 4000000

theorem GaussianSobolev.mollify_L2_convergence_gaussian_continuous {n : ℕ} {g : E n → ℝ} {R : ℝ} (hR : 0 < R)
    (hg_cont : Continuous g) (hg_supp : tsupport g ⊆ Metric.closedBall 0 (2 * R)) :
    Filter.Tendsto (fun ε => eLpNorm (mollify ε g - g) 2 (stdGaussianE n))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by sorry
