-- Prove2me | solution 1 for Gronwall.willett_sqrt
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:40:10.671161+00:00
-- url     : https://prove2.me/submissions/656d6d07-86f4-4417-bef1-2892f93b2a7e

import Mathlib


open MeasureTheory Set Filter
open scoped Topology Interval

namespace Willett

lemma main_pos {u : ℝ → ℝ} {a b t τ : ℝ} (ha : 0 < a) (hb : 0 ≤ b) (htτ : t ≤ τ)
    (hu0 : ∀ s ∈ Icc t τ, 0 ≤ u s)
    (hint : IntegrableOn (fun r => Real.sqrt (u r)) (Icc t τ))
    (h : ∀ s ∈ Icc t τ, u s ≤ a + b * ∫ r in t..s, Real.sqrt (u r)) (η : ℝ) (hη : 0 < η) :
    ∀ s ∈ Icc t τ, Real.sqrt (a + b * ∫ r in t..s, Real.sqrt (u r)) ≤
      Real.sqrt a + (b / 2 + η) * (s - t) := by
  set v : ℝ → ℝ := fun s => a + b * ∫ r in t..s, Real.sqrt (u r) with hv
  have hii : ∀ x ∈ Icc t τ, ∀ z ∈ Icc t τ,
      IntervalIntegrable (fun r => Real.sqrt (u r)) volume x z := by
    intro x hx z hz
    refine (hint.mono_set ?_).intervalIntegrable
    exact uIcc_subset_Icc hx hz
  have hv_cont : ContinuousOn v (Icc t τ) := by
    have := intervalIntegral.continuousOn_primitive_interval (a := t) (b := τ)
      (f := fun r => Real.sqrt (u r)) (μ := volume) (by rwa [uIcc_of_le htτ])
    rw [uIcc_of_le htτ] at this
    exact continuousOn_const.add (continuousOn_const.mul this)
  have hv_diff : ∀ x ∈ Icc t τ, ∀ z ∈ Icc t τ,
      v z - v x = b * ∫ r in x..z, Real.sqrt (u r) := by
    intro x hx z hz
    simp only [hv]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hii t ⟨le_rfl, htτ⟩ x hx) (hii x hx z hz)]
    ring
  have hv_mono : ∀ x ∈ Icc t τ, ∀ z ∈ Icc t τ, x ≤ z → v x ≤ v z := by
    intro x hx z hz hxz
    have := hv_diff x hx z hz
    have : 0 ≤ ∫ r in x..z, Real.sqrt (u r) :=
      intervalIntegral.integral_nonneg hxz (fun r _ => Real.sqrt_nonneg _)
    nlinarith
  have hva : ∀ x ∈ Icc t τ, a ≤ v x := by
    intro x hx
    have := hv_mono t ⟨le_rfl, htτ⟩ x hx hx.1
    simpa [hv] using this
  have hkey : ∀ x ∈ Icc t τ, ∀ z ∈ Icc t τ, x ≤ z →
      v z - v x ≤ b * ((z - x) * Real.sqrt (v z)) := by
    intro x hx z hz hxz
    rw [hv_diff x hx z hz]
    apply mul_le_mul_of_nonneg_left _ hb
    have hsub : Icc x z ⊆ Icc t τ := Icc_subset_Icc hx.1 hz.2
    calc ∫ r in x..z, Real.sqrt (u r) ≤ ∫ r in x..z, Real.sqrt (v z) := by
          refine intervalIntegral.integral_mono_on hxz (hii x hx z hz) intervalIntegrable_const ?_
          intro r hr
          exact Real.sqrt_le_sqrt ((h r (hsub hr)).trans (hv_mono r (hsub hr) z hz hr.2))
      _ = (z - x) * Real.sqrt (v z) := by rw [intervalIntegral.integral_const, smul_eq_mul]
  -- comparison
  have hfc : ContinuousOn (fun s => Real.sqrt (v s)) (Icc t τ) :=
    Real.continuous_sqrt.comp_continuousOn hv_cont
  refine image_le_of_liminf_slope_right_lt_deriv_boundary' (f' := fun _ => b / 2)
    (B' := fun _ => b / 2 + η) hfc ?_ ?_ (by fun_prop) ?_ ?_
  · intro x hx r hr
    have hxI : x ∈ Icc t τ := Ico_subset_Icc_self hx
    have hvx : 0 < v x := ha.trans_le (hva x hxI)
    have hsx : 0 < Real.sqrt (v x) := Real.sqrt_pos.2 hvx
    -- the bound tends to b/2
    have hcw : ContinuousWithinAt v (Ioc x τ) x :=
      (hv_cont x hxI).mono (fun z hz => ⟨hxI.1.trans hz.1.le, hz.2⟩)
    rw [ContinuousWithinAt, nhdsWithin_Ioc_eq_nhdsGT hx.2] at hcw
    have hlim : Tendsto (fun z => b * Real.sqrt (v z) / (Real.sqrt (v z) + Real.sqrt (v x)))
        (𝓝[>] x) (𝓝 (b * Real.sqrt (v x) / (Real.sqrt (v x) + Real.sqrt (v x)))) := by
      have h1 := (Real.continuous_sqrt.tendsto (v x)).comp hcw
      exact ((h1.const_mul b).div (h1.add_const _) (by positivity))
    have hval : b * Real.sqrt (v x) / (Real.sqrt (v x) + Real.sqrt (v x)) = b / 2 := by
      field_simp; ring
    rw [hval] at hlim
    have hev1 : ∀ᶠ z in 𝓝[>] x, b * Real.sqrt (v z) / (Real.sqrt (v z) + Real.sqrt (v x)) < r :=
      hlim (Iio_mem_nhds hr)
    have hev2 : ∀ᶠ z in 𝓝[>] x, z ∈ Ioc x τ := Ioc_mem_nhdsGT hx.2
    refine (hev1.and hev2).frequently.mono ?_
    rintro z ⟨hz1, hz2⟩
    have hzI : z ∈ Icc t τ := ⟨hxI.1.trans hz2.1.le, hz2.2⟩
    have hvz : 0 < v z := ha.trans_le (hva z hzI)
    have hsz : 0 < Real.sqrt (v z) := Real.sqrt_pos.2 hvz
    have hzx : 0 < z - x := sub_pos.2 hz2.1
    rw [slope_def_field]
    refine lt_of_le_of_lt ?_ hz1
    rw [div_le_div_iff₀ hzx (by positivity)]
    have hk := hkey x hxI z hzI hz2.1.le
    have e : (Real.sqrt (v z) - Real.sqrt (v x)) * (Real.sqrt (v z) + Real.sqrt (v x)) =
        v z - v x := by
      rw [show (Real.sqrt (v z) - Real.sqrt (v x)) * (Real.sqrt (v z) + Real.sqrt (v x)) =
        Real.sqrt (v z) ^ 2 - Real.sqrt (v x) ^ 2 by ring, Real.sq_sqrt hvz.le, Real.sq_sqrt hvx.le]
    nlinarith
  · simp [hv]
  · intro x _
    exact ((hasDerivAt_id x).sub_const t |>.const_mul (b / 2 + η) |>.const_add _).hasDerivWithinAt
      |>.congr_deriv (by ring)
  · intro x _ _; linarith

theorem willett {u : ℝ → ℝ} {a b t τ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu0 : ∀ s ∈ Icc t τ, 0 ≤ u s)
    (hint : IntegrableOn (fun r => Real.sqrt (u r)) (Icc t τ))
    (h : ∀ s ∈ Icc t τ, u s ≤ a + b * ∫ r in t..s, Real.sqrt (u r)) :
    ∀ s ∈ Icc t τ, u s ≤ (Real.sqrt a + b / 2 * (s - t)) ^ 2 := by
  intro s hs
  have htτ : t ≤ τ := hs.1.trans hs.2
  have hst : 0 ≤ s - t := sub_nonneg.2 hs.1
  -- the bound for `a + e`, `e > 0`
  have hbd : ∀ e > (0 : ℝ), u s ≤ (Real.sqrt (a + e) + b / 2 * (s - t)) ^ 2 := by
    intro e he
    have hae : 0 < a + e := by linarith
    have h' : ∀ s ∈ Icc t τ, u s ≤ (a + e) + b * ∫ r in t..s, Real.sqrt (u r) := by
      intro s hs; have := h s hs; linarith
    have hsq : ∀ η > (0 : ℝ), Real.sqrt ((a + e) + b * ∫ r in t..s, Real.sqrt (u r)) ≤
        Real.sqrt (a + e) + b / 2 * (s - t) + η := by
      intro η hη
      have hη' : 0 < η / (s - t + 1) := by positivity
      have := main_pos hae hb htτ hu0 hint h' (η / (s - t + 1)) hη' s hs
      have h2 : η / (s - t + 1) * (s - t) ≤ η := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
      nlinarith
    have hsq' : Real.sqrt ((a + e) + b * ∫ r in t..s, Real.sqrt (u r)) ≤
        Real.sqrt (a + e) + b / 2 * (s - t) := le_of_forall_pos_le_add fun η hη => hsq η hη
    have hv0 : 0 ≤ (a + e) + b * ∫ r in t..s, Real.sqrt (u r) := (hu0 s hs).trans (h' s hs)
    calc u s ≤ (a + e) + b * ∫ r in t..s, Real.sqrt (u r) := h' s hs
      _ = Real.sqrt ((a + e) + b * ∫ r in t..s, Real.sqrt (u r)) ^ 2 := (Real.sq_sqrt hv0).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq' 2
  -- let `e → 0`
  have hlim : Tendsto (fun n : ℕ => (Real.sqrt (a + 1 / ((n : ℝ) + 1)) + b / 2 * (s - t)) ^ 2)
      atTop (𝓝 ((Real.sqrt (a + 0) + b / 2 * (s - t)) ^ 2)) := by
    have hc : Continuous (fun e : ℝ => (Real.sqrt (a + e) + b / 2 * (s - t)) ^ 2) := by fun_prop
    exact (hc.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  rw [add_zero] at hlim
  exact ge_of_tendsto' hlim (fun n => hbd _ (by positivity))

end Willett




open MeasureTheory Set

theorem solution {u : ℝ → ℝ} {a b t τ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu0 : ∀ s ∈ Icc t τ, 0 ≤ u s)
    (hint : IntegrableOn (fun r => Real.sqrt (u r)) (Icc t τ))
    (h : ∀ s ∈ Icc t τ, u s ≤ a + b * ∫ r in t..s, Real.sqrt (u r)) :
    ∀ s ∈ Icc t τ, u s ≤ (Real.sqrt a + b / 2 * (s - t)) ^ 2 :=
  Willett.willett ha hb hu0 hint h

