-- Prove2me | Theorems.hex_0b.hex_41.Thm_GaussianSobolev_exists_smooth_compactSupport_approx
-- name    : GaussianSobolev.exists_smooth_compactSupport_approx
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:19:28.768061+00:00
-- url     : https://prove2.me/theorems/0b41edb1-69f0-5237-bec0-62a8d808f7cd
-- title:
--   Gaussian Sobolev: exists smooth compact Support approx
-- statement:
--   For any f ∈ W^{1,2}(γ) with sufficient regularity (differentiable with continuous gradient)
--       and δ > 0, there exists a smooth compactly supported function g
--       such that ‖f - g‖_{W^{1,2}(γ)} < δ.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L174-L297
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L174-L297

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}
set_option maxHeartbeats 400000

theorem GaussianSobolev.exists_smooth_compactSupport_approx (f : E n → ℝ) (hf : MemW12Gaussian n f (stdGaussianE n))
    (hf_diff : Differentiable ℝ f) (hf_grad_cont : Continuous (fun x => fderiv ℝ f x))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : E n → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧
      GaussianSobolevNormSq n (f - g) (stdGaussianE n) < ENNReal.ofReal (δ^2) := by sorry
