-- Prove2me | solution 1 for GaussianSobolev.tendsto_cutoff_W12
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:45:09.477141+00:00
-- url     : https://prove2.me/submissions/b9124cd6-53b8-478a-8aa3-8844f98ad154

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Theorems.hex_b4.hex_f9.Thm_GaussianSobolev_cutoff_L2_convergence
import Theorems.hex_5e.hex_2a.Thm_GaussianSobolev_cutoff_gradient_error_bound
import Theorems.hex_75.hex_4a.Thm_GaussianSobolev_cutoff_gradient_extra_term
import Theorems.hex_8b.hex_9c.Thm_GaussianSobolev_fderiv_zero_at_ball_boundary
import Theorems.hex_23.hex_a2.Thm_GaussianSobolev_eLpNorm_norm_add_le
import Theorems.hex_47.hex_cd.Thm_GaussianSobolev_smoothCutoffR_contDiff
import Theorems.hex_c1.hex_17.Thm_GaussianSobolev_smoothCutoffR_eq_one_of_norm_le
import Theorems.hex_0f.hex_cc.Thm_GaussianSobolev_smoothCutoff_eq_zero_of_ge
import Theorems.hex_99.hex_26.Thm_GaussianSobolev_smoothCutoff_lt_one_of_abs_gt_one


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology
open GaussianSobolev
variable {n : ℕ}
set_option maxHeartbeats 8000000
namespace GaussianSobolev
theorem _root_.solution (f : E n → ℝ) (hf : MemW12Gaussian n f (stdGaussianE n)) :
    Filter.Tendsto (fun R =>
        GaussianSobolevNormSq n (f * smoothCutoffR R - f) (stdGaussianE n))
      Filter.atTop (nhds 0) := by
  -- Extract hypotheses
  obtain ⟨hf_L2, hf_grad⟩ := hf

  -- GaussianSobolevNormSq = ||f||² + ||∇f||²
  simp only [GaussianSobolevNormSq]

  -- The sum of two terms both tending to 0 tends to 0
  have h0 : (0 : ℝ≥0∞) = 0 + 0 := by simp
  rw [h0]
  apply Filter.Tendsto.add

  -- Part 1: ||f * χ_R - f||_2² → 0
  · -- Note: f * χ_R - f = -(f - f * χ_R), so ||f * χ_R - f||_2 = ||f - f * χ_R||_2
    have heq : ∀ R : ℝ, eLpNorm (f * smoothCutoffR R - f) 2 (stdGaussianE n)
        = eLpNorm (f - f * smoothCutoffR R) 2 (stdGaussianE n) := by
      intro R
      have h1 : (f * smoothCutoffR R - f) = -(f - f * smoothCutoffR R) := by
        ext x
        simp only [Pi.mul_apply, Pi.sub_apply, Pi.neg_apply]
        ring
      rw [h1]
      rw [eLpNorm_neg]
    simp_rw [heq]
    -- Now use cutoff_L2_convergence
    have hL2 := cutoff_L2_convergence f hf_L2
    -- Use ENNReal.Tendsto.pow: if a → 0, then a^n → 0^n = 0
    have hsq := ENNReal.Tendsto.pow (n := 2) hL2
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hsq
    exact hsq

  -- Part 2: ||∇(f * χ_R - f)||_2² → 0
  · -- We need to bound ||∇(f * χ_R - f)|| ≤ ||(1-χ_R)∇f|| + ||f∇χ_R||

    -- Get the convergence of the two components
    have hterm1 := cutoff_gradient_error_bound f hf_grad
    have hterm2 := cutoff_gradient_extra_term f hf_L2

    -- The sum of two terms both tending to 0 tends to 0
    have hsum_tendsto : Filter.Tendsto (fun R =>
        eLpNorm (fun x => (1 - smoothCutoffR R x) • fderiv ℝ f x) 2 (stdGaussianE n) +
        eLpNorm (fun x => f x • fderiv ℝ (smoothCutoffR R) x) 2 (stdGaussianE n))
      Filter.atTop (nhds 0) := by
      have h0 : (0 : ℝ≥0∞) = 0 + 0 := by simp
      rw [h0]
      exact Filter.Tendsto.add hterm1 hterm2

    -- The eLpNorm of the gradient is bounded by this sum (by triangle inequality on fderiv)
    have hgrad_tendsto : Filter.Tendsto (fun R =>
        eLpNorm (fun x => ‖fderiv ℝ (f * smoothCutoffR R - f) x‖) 2 (stdGaussianE n))
      Filter.atTop (nhds 0) := by
      -- Use squeeze theorem with eventual bounds (only need R > 0)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tendsto ?_ ?_
      · -- Eventually 0 ≤ LHS (always true for eLpNorm)
        filter_upwards with R
        exact zero_le
      · -- Eventually LHS ≤ RHS (only need for R > 0)
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with R (hR_pos : 0 < R)
        -- Need: ||∇(f * χ_R - f)|| ≤ ||(1-χ_R)∇f|| + ||f∇χ_R||
        rw [eLpNorm_norm (f := fun x => fderiv ℝ (f * smoothCutoffR R - f) x)]
        have hnorm_bound : ∀ x, ‖fderiv ℝ (f * smoothCutoffR R - f) x‖ ≤
            ‖f x • fderiv ℝ (smoothCutoffR R) x‖ + ‖(1 - smoothCutoffR R x) • fderiv ℝ f x‖ := by
          intro x
          -- Now we have hR_pos : 0 < R from the filter
          by_cases hf_diff : DifferentiableAt ℝ f x
          · -- f differentiable: use product rule and triangle inequality
            have hχ_diff : DifferentiableAt ℝ (smoothCutoffR R) x :=
              (smoothCutoffR_contDiff hR_pos).differentiable (WithTop.coe_ne_zero.mpr WithTop.top_ne_zero) x
            have h1 : fderiv ℝ (f * smoothCutoffR R - f) x =
                fderiv ℝ (f * smoothCutoffR R) x - fderiv ℝ f x :=
              fderiv_sub (hf_diff.mul hχ_diff) hf_diff
            rw [h1, fderiv_mul hf_diff hχ_diff]
            have heq : f x • fderiv ℝ (smoothCutoffR R) x + smoothCutoffR R x • fderiv ℝ f x - fderiv ℝ f x =
                f x • fderiv ℝ (smoothCutoffR R) x - (1 - smoothCutoffR R x) • fderiv ℝ f x := by
              ext v
              simp only [sub_apply, add_apply,
                smul_apply, sub_smul, one_smul]
              ring
            rw [heq]
            exact norm_sub_le _ _
          · -- f not differentiable at x: fderiv f x = 0
            have hdf : fderiv ℝ f x = 0 := fderiv_zero_of_not_differentiableAt hf_diff
            simp only [hdf, smul_zero, norm_zero, add_zero]
            -- Need: ‖fderiv (f * χ_R - f) x‖ ≤ ‖f x • fderiv χ_R x‖
            -- Case analysis on whether (f * χ_R - f) is differentiable:
            by_cases hdiff_prod : DifferentiableAt ℝ (f * smoothCutoffR R - f) x
            · -- Product differentiable but f not differentiable at x.
              have hχ_smooth := smoothCutoffR_contDiff (n := n) hR_pos
              have hχ_diff : DifferentiableAt ℝ (smoothCutoffR (n := n) R) x :=
                hχ_smooth.differentiable (WithTop.coe_ne_zero.mpr WithTop.top_ne_zero) x
              have hχ_eq_one : smoothCutoffR R x = 1 := by
                by_contra hne
                have h_nonzero : smoothCutoffR R x - 1 ≠ 0 := sub_ne_zero.mpr hne
                have heq : f * smoothCutoffR R - f = f * (smoothCutoffR R - 1) := by
                  ext y; simp only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply]; ring
                have hdiff_prod' := hdiff_prod
                rw [heq] at hdiff_prod'
                have hf_diff' : DifferentiableAt ℝ f x := by
                  -- Define the functions explicitly
                  let num : E n → ℝ := fun y => f y * (smoothCutoffR R y - 1)
                  let den : E n → ℝ := fun y => smoothCutoffR R y - 1
                  have hnum : DifferentiableAt ℝ num x := by
                    have heq' : num = (f * (smoothCutoffR R - 1)) := by
                      ext y; simp only [Pi.mul_apply, Pi.sub_apply, Pi.one_apply, num]
                    rw [heq']; exact hdiff_prod'
                  have hden : DifferentiableAt ℝ den x :=
                    hχ_diff.sub (differentiableAt_const 1)
                  have hden_ne : den x ≠ 0 := h_nonzero
                  have hden_inv : DifferentiableAt ℝ (fun y => (den y)⁻¹) x :=
                    hden.inv hden_ne
                  have h_div : DifferentiableAt ℝ (num / den) x := by
                    have heq : num / den = fun y => num y * (den y)⁻¹ := by
                      ext y; simp [div_eq_mul_inv, num, den]
                    rw [heq]
                    exact hnum.mul hden_inv
                  -- num / den = f near x (since den is continuous and nonzero at x)
                  have h_ratio_near : f =ᶠ[nhds x] (num / den) := by
                    have h_cont : ContinuousAt den x := hden.continuousAt
                    have h_nhds : ∀ᶠ y in nhds x, den y ≠ 0 :=
                      h_cont.eventually_ne hden_ne
                    filter_upwards [h_nhds] with y hy
                    simp only [Pi.div_apply, num, den]
                    exact (mul_div_cancel_right₀ (f y) hy).symm
                  exact h_div.congr_of_eventuallyEq h_ratio_near
                exact hf_diff hf_diff'
              -- χ_R(x) = 1 means ‖x‖ ≤ R. Case split on strict inequality.
              by_cases hnorm_lt : ‖x‖ < R
              · -- Case ‖x‖ < R: χ_R = 1 in a neighborhood, so f * χ_R - f = 0 locally
                have hball := Metric.ball_mem_nhds x (by linarith : 0 < R - ‖x‖)
                have h_local_zero : ∀ᶠ y in nhds x, (f * smoothCutoffR (n := n) R - f) y = 0 := by
                  filter_upwards [hball] with y hy
                  simp only [Metric.mem_ball, dist_eq_norm] at hy
                  have hy_norm : ‖y‖ < R := by
                    have h1 : ‖y‖ ≤ ‖x‖ + ‖y - x‖ := norm_le_insert' y x
                    linarith
                  have hχ_y : smoothCutoffR R y = 1 := smoothCutoffR_eq_one_of_norm_le hR_pos (le_of_lt hy_norm)
                  simp only [Pi.mul_apply, Pi.sub_apply, hχ_y, mul_one, sub_self]
                have hfderiv_zero : fderiv ℝ (f * smoothCutoffR R - f) x = 0 := by
                  have h_eq : (f * smoothCutoffR (n := n) R - f) =ᶠ[nhds x] (fun _ : E n => (0 : ℝ)) := by
                    filter_upwards [h_local_zero] with y hy; exact hy
                  rw [Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) h_eq]
                  exact fderiv_const_apply (0 : ℝ)
                simp only [hfderiv_zero, norm_zero]
                exact norm_nonneg _
              · -- Case ‖x‖ ≥ R: Since χ_R(x) = 1, we have ‖x‖ ≤ R, so ‖x‖ = R
                push Not at hnorm_lt
                have hnorm_le : ‖x‖ ≤ R := by
                  by_contra hgt; push Not at hgt
                  -- ‖x‖ > R, so ‖x‖/R > 1
                  have hgt' : ‖x‖ / R > 1 := (one_lt_div hR_pos).mpr hgt
                  -- When ‖x‖/R > 1, smoothCutoff (‖x‖/R) < 1, contradicting χ_R(x) = 1
                  have hlt1 : smoothCutoff (‖x‖ / R) < 1 := by
                    by_cases hge2 : ‖x‖ / R ≥ 2
                    · have h0 := smoothCutoff_eq_zero_of_ge (by
                        rw [abs_of_nonneg (div_nonneg (norm_nonneg x) hR_pos.le)]; exact hge2)
                      simp only [h0]; norm_num
                    · push Not at hge2
                      -- 1 < ‖x‖/R, so smoothCutoff < 1 by the lemma
                      have habs1 : 1 < |‖x‖ / R| := by
                        rw [abs_of_nonneg (div_nonneg (norm_nonneg _) hR_pos.le)]; exact hgt'
                      exact smoothCutoff_lt_one_of_abs_gt_one habs1
                  have hχ_eq : smoothCutoff (‖x‖ / R) = 1 := hχ_eq_one
                  linarith [hlt1, hχ_eq]
                have hfderiv_prod_zero : fderiv ℝ (f * smoothCutoffR R - f) x = 0 := by
                  -- Define g = χ_R - 1 as an explicit function
                  let g : E n → ℝ := fun y => smoothCutoffR R y - 1
                  have heq' : f * smoothCutoffR R - f = f * g := by
                    ext y; simp only [Pi.mul_apply, Pi.sub_apply]; ring
                  rw [heq'] at hdiff_prod ⊢
                  have hnorm_eq : ‖x‖ = R := le_antisymm hnorm_le hnorm_lt
                  have hx_ne : x ≠ 0 := by
                    intro hxz; rw [hxz, norm_zero] at hnorm_eq; linarith
                  -- The function is 0 on the closed ball (not just interior)
                  have h_zero_ball : ∀ y, ‖y‖ ≤ R → (f * g) y = 0 := by
                    intro y hy
                    simp only [Pi.mul_apply]
                    have : smoothCutoffR R y = 1 := smoothCutoffR_eq_one_of_norm_le hR_pos hy
                    simp only [g, this, sub_self, mul_zero]
                  -- Apply the helper lemma for fderiv at ball boundary
                  exact fderiv_zero_at_ball_boundary hR_pos hnorm_eq hx_ne h_zero_ball hdiff_prod
                simp only [hfderiv_prod_zero, norm_zero]
                exact norm_nonneg _
            · have h0 : fderiv ℝ (f * smoothCutoffR R - f) x = 0 :=
                fderiv_zero_of_not_differentiableAt hdiff_prod
              simp only [h0, norm_zero]
              exact norm_nonneg _
        -- Lift pointwise bound to eLpNorm bound via triangle inequality
        -- Pre-compute continuity for fderiv of cutoff to avoid repeated elaboration
        have hne : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := WithTop.coe_ne_zero.mpr ENat.top_ne_zero
        have hcont_fderiv : Continuous (fun x : E n => fderiv ℝ (smoothCutoffR (n := n) R) x) :=
          (smoothCutoffR_contDiff (n := n) hR_pos).continuous_fderiv hne
        have hcont_cutoff : Continuous (smoothCutoffR (n := n) R) :=
          (smoothCutoffR_contDiff (n := n) hR_pos).continuous
        -- Define intermediate terms to avoid repeated elaboration
        let term1 := fun x : E n => (1 - smoothCutoffR R x) • fderiv ℝ f x
        let term2 := fun x : E n => f x • fderiv ℝ (smoothCutoffR R) x
        -- Step 1: Use pointwise bound
        have hstep1 : eLpNorm (fun x => fderiv ℝ (f * smoothCutoffR R - f) x) 2 (stdGaussianE n)
            ≤ eLpNorm (fun x => ‖term2 x‖ + ‖term1 x‖) 2 (stdGaussianE n) := by
          apply eLpNorm_mono_real; intro x; exact hnorm_bound x
        -- Step 2: Triangle inequality for eLpNorm using helper
        have hmeas1 : AEStronglyMeasurable term2 (stdGaussianE n) :=
          hf_L2.aestronglyMeasurable.smul hcont_fderiv.aestronglyMeasurable
        have hmeas2 : AEStronglyMeasurable term1 (stdGaussianE n) :=
          ((continuous_const.sub hcont_cutoff).aestronglyMeasurable).smul hf_grad.aestronglyMeasurable
        have hstep2 := eLpNorm_norm_add_le hmeas1 hmeas2
        -- Combine and reorder
        have hreorder : eLpNorm term2 2 (stdGaussianE n) + eLpNorm term1 2 (stdGaussianE n) =
            eLpNorm term1 2 (stdGaussianE n) + eLpNorm term2 2 (stdGaussianE n) := add_comm _ _
        exact le_trans hstep1 (hreorder ▸ hstep2)

    -- Then square the limit using ENNReal.Tendsto.pow
    have hsq := ENNReal.Tendsto.pow (n := 2) hgrad_tendsto
    simp only [zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at hsq
    exact hsq
end GaussianSobolev
