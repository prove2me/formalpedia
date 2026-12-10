-- Prove2me | solution 2 for Mata2024.Bridges.candidateDerivBorelProfile
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T19:17:34.572738+00:00
-- url     : https://prove2.me/submissions/3064eee8-55c7-4861-bf5c-d8c694179600

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (f d e : ℝ→ℝ) (b : ℝ) (hb : 0 < b)
    (h₁ : Cline1 f d) (h₂ : Cline2 f d e) (hEx : ∀ x>b,HasDerivAt f 1 x) :
    ∃ E : ℝ→ℝ, Measurable (deriv f) ∧ Cline2 f (deriv f) E ∧
      (∀ x>b, deriv f x=1 ∧ E x=0) := by
  obtain ⟨⟨hfc, hdc, hder, hgr⟩, -, -, ⟨hem, hel, hei⟩, hae⟩ := h₂
  have hD : ∀ x > 0, deriv f x = d x := fun x hx => (hder x hx).deriv
  have hDm : Measurable (deriv f) := measurable_deriv f
  have hd1 : ∀ x > b, d x = 1 := fun x hx => by
    rw [← hD x (lt_trans hb hx)]; exact (hEx x hx).deriv
  have hdb : d b = 1 := by
    have hc : ContinuousAt d b := hdc.continuousAt (Ioi_mem_nhds hb)
    have : Tendsto d (𝓝[>] b) (𝓝 1) :=
      tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with x hx using (hd1 x hx).symm)
    exact tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) this
  have hDc : ContinuousOn (deriv f) (Ioi 0) :=
    hdc.congr (fun x hx => hD x hx)
  have hDd : ∀ x > 0, HasDerivAt f (deriv f x) x := fun x hx => by
    rw [hD x hx]; exact hder x hx
  -- integral computation
  have key : ∀ x y : ℝ, 0 < x → x ≤ y →
      IntervalIntegrable (indicator (Iic b) e) volume x y ∧
      d y - d x = ∫ u in x..y, indicator (Iic b) e u := by
    intro x y hx hxy
    have hy : 0 < y := lt_of_lt_of_le hx hxy
    obtain ⟨hi, he⟩ := hei x hx y hy hxy
    have hint : ∀ u v : ℝ, 0 < u → u ≤ v → IntervalIntegrable e volume u v :=
      fun u v hu huv => (hei u hu v (lt_of_lt_of_le hu huv) huv).1
    have hIE : ∀ u v : ℝ, u ≤ v → IntervalIntegrable e volume u v →
        IntervalIntegrable (indicator (Iic b) e) volume u v := by
      intro u v huv h
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv] at *
      exact h.indicator measurableSet_Iic
    have hzero : ∀ u v : ℝ, b ≤ u → u ≤ v →
        ∫ t in u..v, indicator (Iic b) e t = 0 := by
      intro u v hu huv
      rw [intervalIntegral.integral_of_le huv]
      have : ∀ t ∈ Ioc u v, indicator (Iic b) e t = 0 := fun t ht =>
        indicator_of_notMem (by simp only [mem_Iic, not_le]; exact lt_of_le_of_lt hu ht.1) _
      rw [setIntegral_congr_fun measurableSet_Ioc this]; simp
    have hlow : ∀ u v : ℝ, u ≤ v → v ≤ b →
        ∫ t in u..v, indicator (Iic b) e t = ∫ t in u..v, e t := by
      intro u v huv hvb
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le huv] at ht
      exact indicator_of_mem (mem_Iic.2 (le_trans ht.2 hvb)) _
    refine ⟨hIE x y hxy hi, ?_⟩
    rcases le_or_gt y b with hyb | hyb
    · rw [hlow x y hxy hyb, ← he]
    · rcases le_or_gt x b with hxb | hxb
      · have h1 : IntervalIntegrable e volume x b := hint x b hx hxb
        have h2 := hzero b y le_rfl hyb.le
        rw [← intervalIntegral.integral_add_adjacent_intervals (hIE x b hxb h1)
          (hIE b y hyb.le (hint b y hb hyb.le)), hzero b y le_rfl hyb.le, hlow x b hxb le_rfl,
          hd1 y hyb, ← hdb]
        have := (hei x hx b hb hxb).2
        rw [add_zero, ← this]
      · rw [hzero x y hxb.le hxy, hd1 y hyb, hd1 x hxb]; simp
  refine ⟨indicator (Iic b) e, hDm, ⟨⟨hfc, hDc, hDd, hgr⟩, hDc, hDd, ⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · exact hem.indicator measurableSet_Iic
  · intro x hx
    obtain ⟨ε, C, hε, h⟩ := hel x hx
    refine ⟨ε, C, hε, fun y hy => ?_⟩
    refine le_trans ?_ (h y hy)
    by_cases hyb : y ∈ Iic b
    · rw [indicator_of_mem hyb]
    · rw [indicator_of_notMem hyb]; simp
  · intro x hx y hy hxy
    obtain ⟨h1, h2⟩ := key x y hx hxy
    refine ⟨h1, ?_⟩
    rw [hD x hx, hD y hy, h2]
  · have hbn : ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)), x ≠ b := by
      rw [ae_restrict_iff' measurableSet_Ioi]
      have : ∀ᵐ x ∂(volume : Measure ℝ), x ≠ b := Measure.ae_ne volume b
      exact this.mono (fun x hx _ => hx)
    filter_upwards [hae, hbn, ae_restrict_mem measurableSet_Ioi] with x hx hxb hx0
    rcases lt_or_gt_of_ne hxb with hlt | hgt
    · refine hx.congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with t ht
        exact indicator_of_mem (mem_Iic.2 (le_of_lt (mem_Iio.1 ht))) _
      · exact indicator_of_mem (mem_Iic.2 hlt.le) _
    · refine (continuousWithinAt_const (b := (0:ℝ))).congr_of_eventuallyEq ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with t ht
        exact indicator_of_notMem (by simpa using ht) _
      · exact indicator_of_notMem (by simpa using hgt) _
  · intro x hx
    exact ⟨by rw [hD x (lt_trans hb hx)]; exact hd1 x hx,
      indicator_of_notMem (by simpa using hx) _⟩
