-- Prove2me | solution 1 for Noba2021.Bridges.killedKernelExpectationRearrangement
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:43:29.115931+00:00
-- url     : https://prove2.me/submissions/56d46014-71f3-4266-9691-734a71220415

import Theorems.hex_9c.hex_05.Thm_Noba2021_Bridges_finiteJumpExitC1FromResolvent
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (a r : ℝ) (ha : 0<a)
    (F B W : ℝ → ℝ)
    (hmon : Monotone F ∨ Antitone F) (hrange : ∀ t, F t∈Icc 0 1)
    (hB : ContDiffOn ℝ 1 B (Ioo 0 a))
    (hW : ContDiffOn ℝ 1 W (Ioi 0)) (hWmon : Monotone W) (hWc : Continuous W)
    (hWneg : ∀ x ≤ 0, W x=0)
    (hR : ∀ x∈Ioo 0 a, F x=B x+r*(∫ y in Ioo (0:ℝ) a,
      (W x*W (a-y)/W a-W (x-y))*(∫ z,F (y+z) ∂μ) ∂volume)) :
    ContDiffOn ℝ 1 F (Ioo 0 a) := by
  let m := (volume : Measure ℝ).restrict (Ioo 0 a)
  let K (y : ℝ) := ∫ z,F (y+z) ∂μ
  haveI : IsFiniteMeasure m := ⟨by
    simp [m,Measure.restrict_apply_univ,Real.volume_Ioo,ENNReal.ofReal_lt_top]⟩
  have hK : Measurable K := by
    have hF := hmon.elim Monotone.measurable Antitone.measurable
    exact (hF.comp (measurable_fst.add measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  have hKB (y : ℝ) : K y∈Icc 0 1 := by
    have H := hmon.elim Monotone.measurable Antitone.measurable
    have hI : Integrable (fun z => F (y+z)) μ :=
      Integrable.of_bound (H.comp (measurable_const.add measurable_id)).aestronglyMeasurable 1
        (Eventually.of_forall (fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (hrange _).1]; exact (hrange _).2))
    exact ⟨integral_nonneg (fun z => (hrange _).1),by
      have hh := integral_mono hI (integrable_const 1) (fun z => (hrange (y+z)).2)
      simpa only [integral_const,probReal_univ,one_smul] using hh⟩
  have hw (u : ℝ) : Integrable (fun y => W (u-y)*K y) m := by
    obtain ⟨C,hC⟩ := (isCompact_Icc.image (hWc.comp (continuous_const.sub continuous_id) :
      Continuous (fun y : ℝ => W (u-y)))).isBounded.subset_ball (0:ℝ)
    refine Integrable.of_bound
      (((hWc.comp (continuous_const.sub continuous_id)).measurable.mul hK).aestronglyMeasurable)
      (max C 0) ?_
    filter_upwards [ae_restrict_mem (μ:=(volume : Measure ℝ)) measurableSet_Ioo] with y hy
    have hh := hC (show W (u-y)∈(fun y : ℝ => W (u-y)) '' Icc (0:ℝ) a from ⟨y,⟨hy.1.le,hy.2.le⟩,rfl⟩)
    rw [Metric.mem_ball,Real.dist_eq,sub_zero] at hh
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hKB y).1]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hKB y).2).trans (hh.le.trans (le_max_left ..))
  let C := (r/W a)*(∫ y,W (a-y)*K y ∂m)
  refine Noba2021.Bridges.finiteJumpExitC1FromResolvent μ a C r ha F B W hmon hrange
    hB hW hWmon hWc hWneg (fun x hx => ?_)
  have h := hR x hx
  change F x=B x+r*(∫ y,(W x*W (a-y)/W a-W (x-y))*K y ∂m) at h
  have he (y : ℝ) : (W x*W (a-y)/W a-W (x-y))*K y =
      (W x/W a)*(W (a-y)*K y)-W (x-y)*K y := by ring
  simp_rw [he] at h
  rw [integral_sub ((hw a).const_mul _) (hw x),integral_const_mul] at h
  rw [h]
  have hI : (∫ y, (Ioo 0 a).indicator K y*W (x-y) ∂(volume : Measure ℝ)) =
      ∫ y,W (x-y)*K y ∂m := by
    rw [← integral_indicator measurableSet_Ioo]
    apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    by_cases h : y∈Ioo (0:ℝ) a <;> simp [h,mul_comm]
  change B x+r*(_-_) = B x+C*W x-r*(∫ y, (Ioo 0 a).indicator K y*W (x-y) ∂volume)
  rw [hI]
  unfold C
  ring
