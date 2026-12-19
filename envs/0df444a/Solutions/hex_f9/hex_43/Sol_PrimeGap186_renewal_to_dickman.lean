-- Prove2me | solution 1 for PrimeGap186.renewal_to_dickman
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T11:55:57.244509+00:00
-- url     : https://prove2.me/submissions/37985e88-b13e-49db-a1d7-231f210e632f

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory Set Filter
open scoped Topology
namespace PrimeGap186.Renewal
variable {k : ℝ} {F : ℝ → ℝ}
lemma slope (hm : Monotone F)
    (hr : ∀ x : ℝ, 0 < x → x * F x = ∫ y in (0:ℝ)..x, 2 * F y - F (y-k))
    (x : ℝ) (hx : 0 < x)
    (cg : ContinuousAt (fun y => 2 * F y - F (y-k)) x) :
    HasDerivAt F ((F x - F (x-k))/x) x := by
  let g := fun y => 2 * F y - F (y-k)
  have hm' : Monotone (fun y => F (y-k)) := fun _ _ h => hm (sub_le_sub_right h _)
  have hg : IntervalIntegrable g volume 0 x :=
    (hm.intervalIntegrable.const_mul 2).sub hm'.intervalIntegrable
  have mg : Measurable g := (measurable_const.mul hm.measurable).sub hm'.measurable
  have hd := intervalIntegral.integral_hasDerivAt_right hg
    mg.stronglyMeasurable.stronglyMeasurableAtFilter cg
  have he := hd.div (hasDerivAt_id' x) hx.ne'
  have eq : F =ᶠ[𝓝 x] fun z => (∫ y in (0:ℝ)..z, g y) / z := by
    filter_upwards [Ioi_mem_nhds hx] with z hz
    dsimp [g]
    rw [← hr z hz, mul_div_cancel_left₀ _ (ne_of_gt hz)]
  have hi : (∫ y in (0:ℝ)..x, g y) = x * F x := (hr x hx).symm
  rw [hi] at he
  have E : (F x - F (x-k))/x = (g x * x - x * F x * 1)/x^2 := by
    unfold g
    field_simp
    ring
  rw [E]
  exact he.congr_of_eventuallyEq eq

lemma linear (hk : 0 < k) (cp : ∀ x, 0 < x → ContinuousAt F x) (hz : ∀ x, x ≤ 0 → F x = 0)
    (hn : F k = k)
    (hd : ∀ x : ℝ, 0 < x → x < k → HasDerivAt F ((F x - F (x-k))/x) x)
    (x : ℝ) (hx : 0 ≤ x) (h : x ≤ k) : F x = x := by
  rcases hx.eq_or_lt with he|hp
  · rw [← he, hz 0 le_rfl]
  have cont : ContinuousOn (fun y => F y / y) (Icc x k) :=
    (show ContinuousOn F (Icc x k) from fun y hy => (cp y (hp.trans_le hy.1)).continuousWithinAt).div continuousOn_id (fun _ hy => (hp.trans_le hy.1).ne')
  have dd (y : ℝ) (hy : y ∈ Ioo x k) : HasDerivAt (fun z => F z / z) 0 y := by
    have py := hp.trans hy.1
    have hh := (hd y py hy.2).div (hasDerivAt_id' y) py.ne'
    rw [hz _ (sub_nonpos.mpr hy.2.le), sub_zero, div_mul_cancel₀ _ py.ne',
      mul_one, sub_self, zero_div] at hh
    exact hh
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h cont
    (f' := fun _ => 0) dd (intervalIntegrable_const)
  simp [hn, hk.ne'] at e
  apply (div_eq_one_iff_eq hp.ne').mp
  linarith
end PrimeGap186.Renewal
open PrimeGap186
theorem solution (k : ℝ) (hk : 0 < k) (F : ℝ → ℝ)
    (hm : Monotone F) (hz : ∀ x, x ≤ 0 → F x = 0)
    (hn : F k = k)
    (hr : ∀ x : ℝ, 0 < x → x * F x = ∫ y in (0:ℝ)..x, 2 * F y - F (y-k)) :
    ∃ ρ : ℝ → ℝ, Continuous ρ ∧ (∀ x ≤ k, ρ x = 1) ∧
      (∀ a b : ℝ, k ≤ a → a ≤ b →
        ρ b = ρ a - ∫ u in a..b, ρ (u-k) / u) ∧
      ∀ a b : ℝ, 0 ≤ a → a ≤ b → F b - F a = ∫ u in a..b, ρ u := by
  let ρ := fun x => if x ≤ k then (1:ℝ) else (F x - F (x-k))/x
  have hm' : Monotone (fun y => F (y-k)) := fun _ _ h => hm (sub_le_sub_right h _)
  have cp (x : ℝ) (hx : 0 < x) : ContinuousAt F x := by
    have hg : Continuous (fun z => ∫ y in (0:ℝ)..z, 2 * F y - F (y-k)) :=
      intervalIntegral.continuous_primitive
        (fun _ _ => (hm.intervalIntegrable.const_mul 2).sub hm'.intervalIntegrable) 0
    apply (hg.continuousAt.div continuousAt_id hx.ne').congr
    filter_upwards [Ioi_mem_nhds hx] with y hy
    dsimp
    rw [← hr y hy, mul_div_cancel_left₀ _ (ne_of_gt hy)]
  have first := Renewal.linear hk cp hz hn (fun x hx h => by
    apply Renewal.slope hm hr x hx
    apply (continuousAt_const.mul (cp x hx) |>.sub (continuousAt_const (y := (0:ℝ)))).congr
    filter_upwards [Iio_mem_nhds h] with y hy
    exact congrArg (fun z => 2 * F y - z) (hz (y-k) (sub_nonpos.mpr (le_of_lt hy))).symm)
  have hc : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases h : 0 < x
    · exact cp x h
    · have hmax : ContinuousAt (fun z : ℝ => max z 0) x := (continuous_id.max continuous_const).continuousAt
      apply ContinuousAt.congr hmax
      filter_upwards [Iio_mem_nhds ((le_of_not_gt h).trans_lt hk)] with y hy
      change max y 0 = F y
      rcases le_total y 0 with he|he
      · rw [max_eq_right he, hz y he]
      · rw [max_eq_left he, first y he (le_of_lt hy)]
  have hd (x : ℝ) (hx : 0 < x) := Renewal.slope hm hr x hx
    (show Continuous (fun y => 2 * F y - F (y-k)) from
      (continuous_const.mul hc).sub (hc.comp (continuous_id.sub continuous_const))).continuousAt
  have eq (x : ℝ) (hx : 0 < x) : ρ x = (F x - F (x-k))/x := by
    dsimp [ρ]
    split_ifs with h
    · rw [first x hx.le h, hz _ (sub_nonpos.mpr h), sub_zero,
        div_self hx.ne']
    · rfl
  have near (x : ℝ) (hx : 0 < x) : ρ =ᶠ[𝓝 x] fun y => (F y - F (y-k))/y := by
    filter_upwards [Ioi_mem_nhds hx] with y hy using eq y hy
  have cr : Continuous ρ := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases h : 0 < x
    · have hcont : ContinuousAt (fun y => (F y - F (y-k))/y) x :=
        (hc.continuousAt.sub (hc.continuousAt.comp (continuousAt_id.sub continuousAt_const))).div
          continuousAt_id h.ne'
      exact hcont.congr (near x h).symm
    · have hnear : (fun _ : ℝ => (1:ℝ)) =ᶠ[𝓝 x] ρ := by
        filter_upwards [Iio_mem_nhds ((le_of_not_gt h).trans_lt hk)] with y hy
        exact (if_pos (le_of_lt hy)).symm
      exact continuousAt_const.congr hnear
  have df (x : ℝ) (hx : 0 < x) : HasDerivAt F (ρ x) x := by rw [eq x hx]; exact hd x hx
  refine ⟨ρ, cr, fun _ h => if_pos h, ?_, ?_⟩
  · intro a b ha hab
    have dd (x : ℝ) (hx : x ∈ Ioo a b) :
        HasDerivAt ρ (-(ρ (x-k) / x)) x := by
      have hp := hk.trans (ha.trans_lt hx.1)
      have hs : HasDerivAt (fun y => F (y-k)) (ρ (x-k)) x := by
        have q := (df (x-k) (sub_pos.mpr (ha.trans_lt hx.1))).comp x
          ((hasDerivAt_id' x).sub_const k)
        rw [mul_one] at q
        exact q
      have h := ((df x hp).sub hs).div (hasDerivAt_id' x) hp.ne'
      rw [show -(ρ (x-k) / x) =
          ((ρ x - ρ (x-k)) * x - (F x - F (x-k)) * 1)/x^2 by
            rw [eq x hp]; field_simp; ring]
      exact h.congr_of_eventuallyEq (near x hp)
    have ci : ContinuousOn (fun u => -(ρ (u-k) / u)) (Icc a b) :=
      (((cr.comp (continuous_id.sub continuous_const)).continuousOn.div continuousOn_id
        (fun _ hu => (hk.trans_le (ha.trans hu.1)).ne'))).neg
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab cr.continuousOn
      (f' := fun u => -(ρ (u-k) / u)) dd
      (ContinuousOn.intervalIntegrable (by rw [Set.uIcc_of_le hab]; exact ci))
    rw [intervalIntegral.integral_neg] at hi
    linarith
  · intro a b ha hab
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hc.continuousOn
      (fun x hx => df x (ha.trans_lt hx.1)) (cr.intervalIntegrable _ _)).symm
