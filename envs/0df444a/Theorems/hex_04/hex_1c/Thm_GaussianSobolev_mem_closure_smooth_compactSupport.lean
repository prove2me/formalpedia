-- Prove2me | Theorems.hex_04.hex_1c.Thm_GaussianSobolev_mem_closure_smooth_compactSupport
-- name    : GaussianSobolev.mem_closure_smooth_compactSupport
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:45:23.274545+00:00
-- url     : https://prove2.me/theorems/041c3d05-42b4-5d7a-bc97-1172784c0a26
-- title:
--   Gaussian Sobolev: mem closure smooth compact Support
-- statement:
--   Alternative formulation: for any regular f ∈ W^{1,2}(γ), f is in the closure of C_c^∞
--       in the Gaussian Sobolev topology.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L320-L325
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianSobolevDense/Density.lean#L320-L325

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}

theorem GaussianSobolev.mem_closure_smooth_compactSupport (f : E n → ℝ) (hf : MemW12Gaussian n f (stdGaussianE n))
    (hf_diff : Differentiable ℝ f) (hf_grad_cont : Continuous (fun x => fderiv ℝ f x)) :
    ∀ ε > 0, ∃ g : E n → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧
      GaussianSobolevNormSq n (f - g) (stdGaussianE n) < ENNReal.ofReal ε := by sorry
