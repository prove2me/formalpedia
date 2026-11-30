-- Prove2me | solution 1 for GaussianSobolev.cutoff_product_rule
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:16:22.757153+00:00
-- url     : https://prove2.me/submissions/400a285d-84fd-4083-8f32-48b62ad363f1

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Theorems.hex_47.hex_cd.Thm_GaussianSobolev_smoothCutoffR_contDiff


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution (f : E n → ℝ) (hf : Differentiable ℝ f) (R : ℝ) (hR : 0 < R) (x : E n) :
    fderiv ℝ (f * smoothCutoffR R) x =
      f x • fderiv ℝ (smoothCutoffR R) x + smoothCutoffR R x • fderiv ℝ f x := by
  have hf_at : DifferentiableAt ℝ f x := hf x
  have hχ_at : DifferentiableAt ℝ (smoothCutoffR R) x :=
    (smoothCutoffR_contDiff hR).differentiable (WithTop.coe_ne_zero.mpr WithTop.top_ne_zero) x
  exact fderiv_mul hf_at hχ_at
end GaussianSobolev
