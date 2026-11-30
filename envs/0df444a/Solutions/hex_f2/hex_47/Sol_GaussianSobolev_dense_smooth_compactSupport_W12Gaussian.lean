-- Prove2me | solution 1 for GaussianSobolev.dense_smooth_compactSupport_W12Gaussian
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:49:02.098378+00:00
-- url     : https://prove2.me/submissions/4b339415-37b1-4981-8fda-2c703640d7de

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Definitions.hex_ba.hex_ab.Def_SLT_GaussianSobolevDense_Density
import Theorems.hex_0b.hex_41.Thm_GaussianSobolev_exists_smooth_compactSupport_approx

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution :
    ∀ f : E n → ℝ, MemW12Gaussian n f (stdGaussianE n) →
    Differentiable ℝ f →
    Continuous (fun x => fderiv ℝ f x) →
    ∀ ε > 0, ∃ g : E n → ℝ, ContDiff ℝ (⊤ : ℕ∞) g ∧ HasCompactSupport g ∧
      GaussianSobolevNormSq n (f - g) (stdGaussianE n) < ENNReal.ofReal ε := by
  intro f hf hf_diff hf_grad_cont ε hε
  have hε' : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  obtain ⟨g, hg_smooth, hg_supp, hg_close⟩ :=
    exists_smooth_compactSupport_approx f hf hf_diff hf_grad_cont hε'
  use g
  refine ⟨hg_smooth, hg_supp, ?_⟩
  calc GaussianSobolevNormSq n (f - g) (stdGaussianE n)
      < ENNReal.ofReal ((Real.sqrt ε)^2) := hg_close
    _ = ENNReal.ofReal ε := by rw [Real.sq_sqrt (le_of_lt hε)]
end GaussianSobolev
