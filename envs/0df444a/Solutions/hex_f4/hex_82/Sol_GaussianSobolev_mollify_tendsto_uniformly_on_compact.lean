-- Prove2me | solution 1 for GaussianSobolev.mollify_tendsto_uniformly_on_compact
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:37:07.729178+00:00
-- url     : https://prove2.me/submissions/436c1da6-bc9f-425d-b24e-78ffc6844d9c

import Definitions.hex_0c.hex_b9.Def_SLT_GaussianSobolevDense_Defs
import Definitions.hex_b4.hex_a1.Def_SLT_GaussianSobolevDense_Cutoff
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Definitions.hex_76.hex_d0.Def_SLT_GaussianSobolevDense_Mollification
import Theorems.hex_97.hex_39.Thm_GaussianSobolev_stdMollifierPi_contDiff
import Theorems.hex_45.hex_df.Thm_GaussianSobolev_stdMollifierPi_hasCompactSupport
import Theorems.hex_aa.hex_50.Thm_GaussianSobolev_stdMollifierPi_integral_eq_one
import Theorems.hex_d6.hex_d5.Thm_GaussianSobolev_stdMollifierPi_nonneg
import Theorems.hex_70.hex_80.Thm_GaussianSobolev_stdMollifierPi_tsupport_subset


set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology GaussianMeasure
open scoped ENNReal NNReal Topology Convolution Pointwise
open GaussianSobolev
variable {n : ℕ}
set_option maxHeartbeats 400000
namespace GaussianSobolev
theorem _root_.solution {n : ℕ} {g : E n → ℝ} {K : Set (E n)}
    (hK : IsCompact K) (hg_cont : Continuous g) :
    TendstoUniformlyOn (fun ε => mollify ε g) g (nhdsWithin 0 (Set.Ioi 0)) K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro δ hδ
  have hg_unif : UniformContinuousOn g (K + Metric.closedBall 0 1) := by
    apply IsCompact.uniformContinuousOn_of_continuous
    · exact hK.add (isCompact_closedBall (0 : E n) 1)
    · exact hg_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hg_unif
  obtain ⟨η, hη_pos, hη_unif⟩ := hg_unif (δ / 2) (by linarith)
  have hsqrt_pos : 0 < Real.sqrt n + 1 := by linarith [Real.sqrt_nonneg n]
  have hε₀ : 0 < min (η / (Real.sqrt n + 1)) (1 / (Real.sqrt n + 1)) := by
    apply lt_min
    · exact div_pos hη_pos hsqrt_pos
    · exact div_pos one_pos hsqrt_pos
  apply mem_nhdsWithin.mpr
  use Metric.ball 0 (min (η / (Real.sqrt n + 1)) (1 / (Real.sqrt n + 1)))
  refine ⟨Metric.isOpen_ball, Metric.mem_ball_self hε₀, ?_⟩
  intro ε ⟨hε_ball, hε_pos_mem⟩
  simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hε_ball
  simp only [Set.mem_Ioi] at hε_pos_mem
  have hε_pos : 0 < ε := hε_pos_mem
  have hε_small : ε < min (η / (Real.sqrt n + 1)) (1 / (Real.sqrt n + 1)) := lt_of_abs_lt hε_ball
  intro x hx
  have hε_lt_1 : ε < 1 := by
    have h := lt_of_lt_of_le hε_small (min_le_right _ _)
    have hsqrt_le : 1 ≤ Real.sqrt n + 1 := by linarith [Real.sqrt_nonneg n]
    calc ε < 1 / (Real.sqrt n + 1) := h
      _ ≤ 1 / 1 := by
        apply div_le_div_of_nonneg_left zero_le_one one_pos hsqrt_le
      _ = 1 := div_one 1
  have hε_η : ε * Real.sqrt n < η := by
    have h1 : ε < η / (Real.sqrt n + 1) := lt_of_lt_of_le hε_small (min_le_left _ _)
    have h2 : ε * (Real.sqrt n + 1) < η := by
      calc ε * (Real.sqrt n + 1) < (η / (Real.sqrt n + 1)) * (Real.sqrt n + 1) := by
            apply mul_lt_mul_of_pos_right h1
            linarith [Real.sqrt_nonneg n]
        _ = η := by field_simp
    calc ε * Real.sqrt n ≤ ε * (Real.sqrt n + 1) := by
          apply mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hε_pos)
      _ < η := h2
  have hε_sqrtn_lt_1 : ε * Real.sqrt n < 1 := by
    have h1 : ε < 1 / (Real.sqrt n + 1) := lt_of_lt_of_le hε_small (min_le_right _ _)
    have h2 : ε * (Real.sqrt n + 1) < 1 := by
      calc ε * (Real.sqrt n + 1) < (1 / (Real.sqrt n + 1)) * (Real.sqrt n + 1) := by
            apply mul_lt_mul_of_pos_right h1 hsqrt_pos
        _ = 1 := by field_simp
    calc ε * Real.sqrt n ≤ ε * (Real.sqrt n + 1) := by
          apply mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hε_pos)
      _ < 1 := h2
  rw [dist_eq_norm, Real.norm_eq_abs]
  simp only [mollify]
  have h_int_one := stdMollifierPi_integral_eq_one (n := n) hε_pos
  rw [show g x = ∫ y, g x * stdMollifierPi n ε y by
    rw [MeasureTheory.integral_const_mul, h_int_one, mul_one]]
  rw [← integral_sub]
  · have h_bound : |∫ y, g (x - y) * stdMollifierPi n ε y - g x * stdMollifierPi n ε y| ≤ δ / 2 := by
      calc |∫ y, g (x - y) * stdMollifierPi n ε y - g x * stdMollifierPi n ε y|
          = |∫ y, (g (x - y) - g x) * stdMollifierPi n ε y| := by
            congr 1; congr 1; ext y; ring
        _ ≤ ∫ y, |(g (x - y) - g x) * stdMollifierPi n ε y| := abs_integral_le_integral_abs
        _ = ∫ y, |g (x - y) - g x| * stdMollifierPi n ε y := by
            congr 1; ext y
            rw [abs_mul, abs_of_nonneg (stdMollifierPi_nonneg ε hε_pos y)]
        _ ≤ ∫ y, (δ / 2) * stdMollifierPi n ε y := by
            apply integral_mono_of_nonneg
            · exact ae_of_all _ fun y => mul_nonneg (abs_nonneg _) (stdMollifierPi_nonneg ε hε_pos y)
            · exact Integrable.const_mul ((stdMollifierPi_contDiff hε_pos).continuous.integrable_of_hasCompactSupport
                (stdMollifierPi_hasCompactSupport hε_pos)) _
            · apply ae_of_all _
              intro y
              by_cases hy_supp : y ∈ tsupport (stdMollifierPi n ε)
              · have hy_norm : ‖y‖ ≤ ε * Real.sqrt n := by
                  have := stdMollifierPi_tsupport_subset hε_pos hy_supp
                  rwa [Metric.mem_closedBall, dist_zero_right] at this
                have hdist : dist (x - y) x < η := by
                  simp only [dist_eq_norm]
                  rw [show x - y - x = -y by abel]
                  rw [norm_neg]
                  exact lt_of_le_of_lt hy_norm hε_η
                have hxy_mem : x - y ∈ K + Metric.closedBall 0 1 := by
                  rw [sub_eq_add_neg]
                  refine Set.add_mem_add hx ?_
                  simp only [Metric.mem_closedBall, dist_zero_right, norm_neg]
                  exact le_of_lt (lt_of_le_of_lt hy_norm hε_sqrtn_lt_1)
                have hx_mem : x ∈ K + Metric.closedBall 0 1 := by
                  rw [← add_zero x]
                  exact Set.add_mem_add hx (Metric.mem_closedBall_self (by linarith : (0 : ℝ) ≤ 1))
                have hg_close := hη_unif (x - y) hxy_mem x hx_mem hdist
                simp only [dist_eq_norm, Real.norm_eq_abs] at hg_close
                exact mul_le_mul_of_nonneg_right (le_of_lt hg_close) (stdMollifierPi_nonneg ε hε_pos y)
              · have hy_not_supp : y ∉ Function.support (stdMollifierPi n ε) :=
                  fun h => hy_supp (subset_closure h)
                have hy_zero : stdMollifierPi n ε y = 0 := Function.notMem_support.mp hy_not_supp
                simp only [hy_zero, mul_zero, le_refl]
        _ = (δ / 2) * ∫ y, stdMollifierPi n ε y := MeasureTheory.integral_const_mul _ _
        _ = (δ / 2) * 1 := by rw [h_int_one]
        _ = δ / 2 := mul_one _
    have h_neg : ∫ a, g x * stdMollifierPi n ε a - g (x - a) * stdMollifierPi n ε a =
                 -(∫ y, g (x - y) * stdMollifierPi n ε y - g x * stdMollifierPi n ε y) := by
      rw [← integral_neg]
      congr 1
      ext y
      ring
    rw [h_neg, abs_neg]
    linarith [h_bound]
  · exact Integrable.const_mul ((stdMollifierPi_contDiff hε_pos).continuous.integrable_of_hasCompactSupport
      (stdMollifierPi_hasCompactSupport hε_pos)) (g x)
  · have hg_sub_cont : Continuous (fun y => g (x - y)) := hg_cont.comp (continuous_sub_left x)
    have hprod_cont : Continuous (fun y => g (x - y) * stdMollifierPi n ε y) :=
      hg_sub_cont.mul (stdMollifierPi_contDiff hε_pos).continuous
    have hprod_supp : HasCompactSupport (fun y => g (x - y) * stdMollifierPi n ε y) :=
      (stdMollifierPi_hasCompactSupport hε_pos).mul_left
    exact hprod_cont.integrable_of_hasCompactSupport hprod_supp
end GaussianSobolev
