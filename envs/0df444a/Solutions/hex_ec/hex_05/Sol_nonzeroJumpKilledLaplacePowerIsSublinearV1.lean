-- Prove2me | solution 1 for nonzeroJumpKilledLaplacePowerIsSublinearV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T21:32:00.874607+00:00
-- url     : https://prove2.me/submissions/6e412a24-aab7-4af0-b3d5-ee8e118fdb2b

import Mathlib
import Theorems.hex_91.hex_1d.Thm_Kyprianou_Ch05_killedLaplaceExponentSlopeLimitV1
open Set Filter MeasureTheory Kyprianou.Ch05
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution
    (eta d C p : ℝ) (H : Measure ℝ) (φ : ℝ → ℝ)
    (hφ : IsKilledLaplaceTriplet eta d H φ) (hC : 0 < C)
    (hH : ∃ u : ℝ, 0 < u ∧ 0 < H (Ioi u))
    (hPow : ∀ r : ℝ, 0 < r → φ r = C*r^p) : p < 1 := by
  have hSlope := killedLaplaceExponentSlopeLimitV1 eta d H φ hφ
  have hEq : (fun r : ℝ => φ r/r) =ᶠ[atTop] (fun r => C * r^(p-1)) := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    rw [hPow r hr,Real.rpow_sub hr,Real.rpow_one,mul_div_assoc]
  have hLimit := hSlope.congr' hEq
  have hUpper : p ≤ 1 := by
    by_contra! hp
    have hr : Tendsto (fun r : ℝ => r^(p-1)) atTop atTop := by
      have hl : Tendsto (fun r : ℝ => (p-1)*Real.log r) atTop atTop :=
        (tendsto_const_mul_atTop_of_pos (sub_pos.mpr hp)).2 Real.tendsto_log_atTop
      apply (Real.tendsto_exp_atTop.comp hl).congr'
      filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
      simp only [Function.comp_apply]
      rw [Real.rpow_def_of_pos hr, mul_comm]
    have hg := (tendsto_const_mul_atTop_of_pos hC).2 hr
    have hlo : ∀ᶠ r : ℝ in atTop, C*r^(p-1) < d+1 :=
      hLimit.eventually (eventually_lt_nhds (show d < d+1 by linarith))
    have hhi : ∀ᶠ r : ℝ in atTop, d+1 ≤ C*r^(p-1) :=
      hg.eventually (eventually_ge_atTop (d+1))
    obtain ⟨r,hr₁,hr₂⟩ := (hlo.and hhi).exists
    exact (not_le_of_gt hr₁) hr₂
  by_contra! hh
  have hp : p = 1 := le_antisymm hUpper hh
  have hd : d = C := by
    exact tendsto_nhds_unique hLimit (by simpa [hp] using (tendsto_const_nhds (x := C) (f := atTop)))
  obtain ⟨u,hu,hHu⟩ := hH
  let f (x : ℝ) := 1-Real.exp (-(max x 0))
  have hf (x : ℝ) : 0 ≤ f x := by
    dsimp [f]
    have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right x 0))
    linarith
  have hFm : Measurable f := by dsimp [f]; fun_prop
  have hDominates : Integrable (fun x : ℝ => min (1:ℝ) x) (H.restrict (Ioi 0)) := by
    apply Integrable.congr (f := fun x : ℝ => min (1:ℝ) |x|)
    · refine ⟨(show Measurable fun x : ℝ => min 1 |x| by fun_prop).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => le_min zero_le_one (abs_nonneg x))).mpr ?_⟩
      convert hφ.2.2.2.1 using 1
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem (μ := H) (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))] with x hx
      rw [abs_of_nonneg (le_of_lt hx)]
    · filter_upwards [ae_restrict_mem (μ := H) (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))] with x hx
      rw [abs_of_nonneg (le_of_lt hx)]
  have hInt : Integrable f (H.restrict (Ioi 0)) := by
    refine hDominates.mono' hFm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := H) (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))] with x hx
    rw [Real.norm_of_nonneg (hf x)]
    apply le_min
    · dsimp [f]; linarith [Real.exp_pos (-(max x 0))]
    · have hx0 : 0 ≤ x := le_of_lt hx
      simp only [f,max_eq_left hx0]
      linarith [Real.add_one_le_exp (-x)]
  have hsupp : Ioi u ⊆ Function.support f := by
    intro z hz
    have hz0 : 0 < z := hu.trans hz
    have he : Real.exp (-z) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz0)
    exact (show 0 < f z by dsimp [f]; rw [max_eq_left hz0.le]; linarith).ne'
  have hIpos : 0 < ∫ x in Ioi (0:ℝ), f x ∂H := by
    apply (integral_pos_iff_support_of_nonneg hf hInt).2
    have hme : H.restrict (Ioi 0) (Ioi u) = H (Ioi u) := by
      rw [Measure.restrict_apply measurableSet_Ioi,inter_eq_left.mpr (Ioi_subset_Ioi hu.le)]
    exact (hme.symm ▸ hHu).trans_le (measure_mono hsupp)
  have hJ : 0 < ∫ x in Ioi (0:ℝ), (1-Real.exp (-1*x)) ∂H := by
    convert hIpos using 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := H) (measurableSet_Ioi : MeasurableSet (Ioi (0:ℝ)))] with x hx
    have hx0 : 0 ≤ x := (show (0:ℝ) < x from hx).le
    simp [f,max_eq_left hx0]
  have h1 := hφ.2.2.2.2 1 zero_le_one
  have h2 := hPow 1 zero_lt_one
  rw [Real.one_rpow,mul_one] at h2
  simp only [mul_one,one_mul,neg_mul] at h1 hJ
  linarith [hφ.1]
