-- Prove2me | solution 1 for GaussianSobolev.tendsto_mollify_W12
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:47:49.151279+00:00
-- url     : https://prove2.me/submissions/26adc83e-b352-45e7-9c20-443e0cebd832

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Theorems.hex_5e.hex_49.Thm_GaussianSobolev_mollify_smooth
import Theorems.hex_36.hex_da.Thm_GaussianSobolev_mollify_L2_convergence_gaussian_continuous
import Theorems.hex_15.hex_ff.Thm_GaussianSobolev_cutoff_product_support
import Theorems.hex_05.hex_de.Thm_GaussianSobolev_cutoff_product_differentiable
import Theorems.hex_7e.hex_1d.Thm_GaussianSobolev_cutoff_product_fderiv_continuous
import Theorems.hex_9d.hex_d0.Thm_GaussianSobolev_cutoff_product_hasCompactSupport
import Theorems.hex_88.hex_9e.Thm_GaussianSobolev_gradient_L2_convergence_gaussian

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology Convolution Pointwise
open GaussianSobolev
variable {n : ℕ}
namespace GaussianSobolev
theorem _root_.solution {n : ℕ} (f : E n → ℝ) {R : ℝ} (hR : 0 < R)
    (hf_diff : Differentiable ℝ f)
    (hf_grad_cont : Continuous (fun x => fderiv ℝ f x)) :
    Filter.Tendsto (fun ε =>
        GaussianSobolevNormSq n (mollify ε (f * smoothCutoffR R) - f * smoothCutoffR R) (stdGaussianE n))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  set g := f * smoothCutoffR R
  have hg_supp : tsupport g ⊆ Metric.closedBall 0 (2 * R) := cutoff_product_support hR
  have hg_diff : Differentiable ℝ g := cutoff_product_differentiable hR hf_diff
  have hg_grad_cont : Continuous (fun x => fderiv ℝ g x) :=
    cutoff_product_fderiv_continuous hR hf_diff hf_grad_cont
  have hg_cont : Continuous g := hg_diff.continuous
  simp only [GaussianSobolevNormSq]
  have h0 : (0 : ℝ≥0∞) = 0 + 0 := by simp
  rw [h0]
  apply Filter.Tendsto.add
  · have h_L2 : Filter.Tendsto (fun ε => eLpNorm (mollify ε g - g) 2 (stdGaussianE n))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      mollify_L2_convergence_gaussian_continuous hR hg_cont hg_supp
    have h_sq : Filter.Tendsto (fun x : ℝ≥0∞ => x ^ (2 : ℕ)) (nhds 0) (nhds 0) := by
      have h_cont := ENNReal.continuous_pow 2
      have h := h_cont.tendsto (0 : ℝ≥0∞)
      simp only [zero_pow (by norm_num : 2 ≠ 0)] at h
      exact h
    exact Filter.Tendsto.comp h_sq h_L2
  · have h_fderiv_eq : ∀ ε > 0, ∀ x,
        ‖fderiv ℝ (mollify ε g - g) x‖ = ‖fderiv ℝ (mollify ε g) x - fderiv ℝ g x‖ := by
      intro ε hε x
      congr 1
      have hm_diff : DifferentiableAt ℝ (mollify ε g) x := by
        have hg_compact : HasCompactSupport g := cutoff_product_hasCompactSupport hR
        have hg_int : LocallyIntegrable g volume := hg_diff.continuous.locallyIntegrable
        exact (mollify_smooth hg_compact hg_int hε).differentiable
          (WithTop.coe_ne_zero.mpr ENat.top_ne_zero) |>.differentiableAt
      have hg_diff_at : DifferentiableAt ℝ g x := hg_diff x
      rw [fderiv_sub hm_diff hg_diff_at]

    -- Now use gradient_L2_convergence_gaussian
    have h_grad : Filter.Tendsto
        (fun ε => eLpNorm (fun x => ‖fderiv ℝ (mollify ε g) x - fderiv ℝ g x‖) 2 (stdGaussianE n))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      gradient_L2_convergence_gaussian hR hg_diff hg_grad_cont hg_supp

    -- Rewrite using h_fderiv_eq
    have h_eq : ∀ᶠ ε in nhdsWithin 0 (Set.Ioi 0),
        eLpNorm (fun x => ‖fderiv ℝ (mollify ε g - g) x‖) 2 (stdGaussianE n) =
        eLpNorm (fun x => ‖fderiv ℝ (mollify ε g) x - fderiv ℝ g x‖) 2 (stdGaussianE n) := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      congr 1
      ext x
      exact h_fderiv_eq ε hε x

    -- Tendsto with eventually equal functions
    have h_grad' : Filter.Tendsto
        (fun ε => eLpNorm (fun x => ‖fderiv ℝ (mollify ε g - g) x‖) 2 (stdGaussianE n))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
      h_grad.congr' (h_eq.mono (fun _ h => h.symm))

    -- Squared norm → 0 when norm → 0
    have h_sq : Filter.Tendsto (fun x : ℝ≥0∞ => x ^ (2 : ℕ)) (nhds 0) (nhds 0) := by
      have h_cont := ENNReal.continuous_pow 2
      have h := h_cont.tendsto (0 : ℝ≥0∞)
      simp only [zero_pow (by norm_num : 2 ≠ 0)] at h
      exact h

    exact Filter.Tendsto.comp h_sq h_grad'
end GaussianSobolev
