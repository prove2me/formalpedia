-- Prove2me | solution 1 for RefractedLevy2010.Bridges.roughDriverLevelAvoidance
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T11:06:56.387873+00:00
-- url     : https://prove2.me/submissions/32651c0b-a58a-4f1b-88d4-25f141b1e198

import Mathlib
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

open MeasureTheory Set Filter
open scoped Topology

theorem solution (F : ℝ → ℝ) (hF : Measurable F) (δ : ℝ) :
    (∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      liminf (fun n : ℕ => ENNReal.ofReal (((n : ℝ)+1) *
        ∫ s in t..(t+1/((n : ℝ)+1)),
          if |F s - F t| ≤ δ*(s-t) then (1 : ℝ) else 0)) atTop = 0) →
    ∀ (C : ℝ → ℝ) (b : ℝ), Measurable C →
      (∀ t s : ℝ, 0 ≤ t → t ≤ s → 0 ≤ C s-C t ∧ C s-C t ≤ δ*(s-t)) →
      ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), F t-C t ≠ b := by
  classical
  intro hR C b hCm hC
  let f : ℝ → ℝ := fun t => if F t-C t = b then 1 else 0
  have hf : Measurable f :=
    measurable_const.ite (measurableSet_eq_fun (hF.sub hCm) measurable_const) measurable_const
  have hf1 (t : ℝ) : ‖f t‖ ≤ ‖(1 : ℝ)‖ := by
    dsimp [f]
    split_ifs <;> simp
  have hfL : LocallyIntegrable f volume :=
    (locallyIntegrable_const (1 : ℝ)).mono hf.aestronglyMeasurable (Eventually.of_forall hf1)
  have hDD : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ c : ℝ,
      HasDerivAt (fun x => ∫ s in c..x, f s) (f t) t :=
    ae_mono Measure.restrict_le_self (LocallyIntegrable.ae_hasDerivAt_integral hfL)
  filter_upwards [hR,hDD,ae_restrict_mem measurableSet_Ioi (μ := volume)] with t htd ht ht0
  intro htf
  let e : ℕ → ℝ := fun n => 1/((n : ℝ)+1)
  let L (n : ℕ) := ((n : ℝ)+1) * ∫ s in t..(t+e n), if |F s-F t| ≤ δ*(s-t) then (1 : ℝ) else 0
  have he (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  have hlocal : HasDerivAt (fun u => ∫ s in t..u, f s) 1 t := by simpa [f,htf] using ht t
  have hte : Tendsto (fun n => t+e n) atTop (𝓝[≠] t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => ?_⟩
    · simpa only [add_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto e atTop (𝓝 0)).const_add t
    · exact ne_of_gt (lt_add_of_pos_right _ (he n))
  have hT := (hasDerivAt_iff_tendsto_slope.mp hlocal).comp hte
  have hT' : Tendsto (fun n : ℕ => ((n : ℝ)+1)*∫ s in t..(t+e n), f s) atTop (𝓝 1) := by
    refine hT.congr fun n => ?_
    rw [Function.comp_apply,slope_fun_def_field]
    change ((∫ s in t..(t+e n), f s) - (∫ s in t..t, f s))/(t+e n-t) = _
    rw [intervalIntegral.integral_same,sub_zero,add_sub_cancel_left]
    dsimp [e]
    field_simp
    <;> ring
  have hdom (n : ℕ) : ((n : ℝ)+1)*∫ s in t..(t+e n), f s ≤ L n := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hle : t ≤ t+e n := by linarith [he n]
    apply intervalIntegral.integral_mono_on hle
    · exact intervalIntegrable_iff.mpr ((hfL.integrableOn_isCompact isCompact_Icc).mono_set
          (by rw [uIoc_of_le hle]; exact Ioc_subset_Icc_self))
    · have hg : Measurable (fun s : ℝ => if |F s-F t| ≤ δ*(s-t) then (1 : ℝ) else 0) :=
        measurable_const.ite
          (measurableSet_le (hF.sub measurable_const).abs
            (measurable_const.mul (measurable_id.sub measurable_const))) measurable_const
      exact (intervalIntegrable_const (c := (1 : ℝ))).mono_fun hg.aestronglyMeasurable
        (Eventually.of_forall fun s => by dsimp; split_ifs <;> simp)
    · intro s hs
      by_cases hfs : F s-C s = b
      · have hc := hC t s (mem_Ioi.mp ht0).le hs.1
        have hEq : F s-F t = C s-C t := by linarith
        have hab : |F s-F t| ≤ δ*(s-t) := by rw [hEq,abs_of_nonneg hc.1]; exact hc.2
        simp only [f,if_pos hfs,if_pos hab,le_rfl]
      · simp only [f,if_neg hfs]
        split_ifs <;> norm_num
  have hhalf : ∀ᶠ n in atTop, (1/2 : ℝ) ≤ L n :=
    ((tendsto_order.mp hT').1 (1/2 : ℝ) (by norm_num)).mono fun n hn => hn.le.trans (hdom n)
  have H : ENNReal.ofReal (1/2 : ℝ) ≤ liminf (fun n => ENNReal.ofReal (L n)) atTop :=
    le_liminf_of_le (by isBoundedDefault) (hhalf.mono fun n hn => ENNReal.ofReal_le_ofReal hn)
  have H0 : liminf (fun n => ENNReal.ofReal (L n)) atTop = 0 := htd
  rw [H0] at H
  exact (ENNReal.ofReal_pos.mpr (by norm_num : 0 < (1/2 : ℝ))).not_ge H
