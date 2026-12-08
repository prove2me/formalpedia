-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.monotone_pointwise_of_weighted_window_limits
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T12:19:07.27334+00:00
-- url     : https://prove2.me/submissions/8bd87b92-174f-4aa5-92de-179812e0aa4d

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Pseudo.Basic

open MeasureTheory Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (F : ℕ → ℝ → ℝ) (W w : ℝ → ℝ)
    (hC : ContinuousOn W (Ioi 0)) (hw : ContinuousOn w (Ioi 0))
    (hwP : ∀ x > 0, 0 < w x)
    (hFC : ∀ n, ContinuousOn (F n) (Ioi 0))
    (hMono : ∀ n, MonotoneOn (F n) (Ioi 0))
    (hI : ∀ a b, 0 < a → a < b →
      Tendsto (fun n => ∫ y in a..b, w y*F n y) atTop (𝓝 (∫ y in a..b, w y*W y))) :
    ∀ x > 0, Tendsto (fun n => F n x) atTop (𝓝 (W x)) := by
  intro x hx
  have H := (hC x hx).continuousAt (Ioi_mem_nhds hx)
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨r,hr,hnear⟩ := Metric.continuousAt_iff.1 H (ε/2) (by linarith)
  let d := min (r/2) (x/2)
  have hd : 0 < d := lt_min (by positivity) (by positivity)
  have hdr : d < r := (min_le_left _ _).trans_lt (by linarith)
  have hdx : d < x := (min_le_right _ _).trans_lt (by linarith)
  have hbox (y : ℝ) (hy : y ∈ Icc (x-d) (x+d)) : |W y-W x| < ε/2 := by
    have H' : dist y x < r := by
      rw [Real.dist_eq]
      exact (abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩ : |y-x| ≤ d).trans_lt hdr
    simpa only [Real.dist_eq] using hnear H'
  let a := x-d
  let b := x+d
  have ha : 0 < a := sub_pos.mpr hdx
  have hax : a < x := by dsimp [a]; linarith
  have hxb : x < b := by dsimp [b]; linarith
  have hL : Icc a x ⊆ Ioi 0 := fun _ h => ha.trans_le h.1
  have hR : Icc x b ⊆ Ioi 0 := fun _ h => hx.trans_le h.1
  let L := ∫ y in a..x, w y
  let R := ∫ y in x..b, w y
  have hpL : 0 < L := intervalIntegral.integral_pos hax (hw.mono hL)
    (fun y hy => (hwP y (ha.trans hy.1)).le) ⟨x,⟨hax.le,le_rfl⟩,hwP x hx⟩
  have hpR : 0 < R := intervalIntegral.integral_pos hxb (hw.mono hR)
    (fun y hy => (hwP y (hx.trans hy.1)).le) ⟨x,⟨le_rfl,hxb.le⟩,hwP x hx⟩
  have hLI : IntervalIntegrable w volume a x := (hw.mono hL).intervalIntegrable_of_Icc hax.le
  have hRI : IntervalIntegrable w volume x b := (hw.mono hR).intervalIntegrable_of_Icc hxb.le
  have hLW (y : ℝ) (hy : y ∈ Icc a x) : w y*(W x-ε/2) ≤ w y*W y := by
    have ht := (abs_lt.mp (hbox y ⟨hy.1,hy.2.trans hxb.le⟩)).1
    exact mul_le_mul_of_nonneg_left (by linarith) (hwP y (hL hy)).le
  have hRW (y : ℝ) (hy : y ∈ Icc x b) : w y*W y ≤ w y*(W x+ε/2) := by
    have ht := (abs_lt.mp (hbox y ⟨hax.le.trans hy.1,hy.2⟩)).2
    exact mul_le_mul_of_nonneg_left (by linarith) (hwP y (hR hy)).le
  have hL' := intervalIntegral.integral_mono_on hax.le (hLI.mul_const (W x-ε/2))
    (((hw.mul hC).mono hL).intervalIntegrable_of_Icc hax.le) hLW
  have hR' := intervalIntegral.integral_mono_on hxb.le
    (((hw.mul hC).mono hR).intervalIntegrable_of_Icc hxb.le) (hRI.mul_const (W x+ε/2)) hRW
  rw [intervalIntegral.integral_mul_const] at hL' hR'
  have hl : L*(W x-ε) < ∫ y in a..x, w y*W y :=
    (mul_lt_mul_of_pos_left (by linarith) hpL).trans_le hL'
  have hh : (∫ y in x..b, w y*W y) < R*(W x+ε) :=
    hR'.trans_lt (mul_lt_mul_of_pos_left (by linarith) hpR)
  have hLf := (tendsto_order.1 (hI a x ha hax)).1 _ hl
  have hRf := (tendsto_order.1 (hI x b hx hxb)).2 _ hh
  filter_upwards [hLf,hRf] with n hn hn'
  have hlF := intervalIntegral.integral_mono_on hax.le
    (((hw.mul (hFC n)).mono hL).intervalIntegrable_of_Icc hax.le) (hLI.mul_const (F n x))
    (fun y hy => mul_le_mul_of_nonneg_left (hMono n (hL hy) hx hy.2) (hwP y (hL hy)).le)
  have hrF := intervalIntegral.integral_mono_on hxb.le (hRI.mul_const (F n x))
    (((hw.mul (hFC n)).mono hR).intervalIntegrable_of_Icc hxb.le)
    (fun y hy => mul_le_mul_of_nonneg_left (hMono n hx (hR hy) hy.1) (hwP y (hR hy)).le)
  rw [intervalIntegral.integral_mul_const] at hlF hrF
  have hleft := lt_of_mul_lt_mul_left (hn.trans_le hlF) hpL.le
  have hright := lt_of_mul_lt_mul_left (hrF.trans_lt hn') hpR.le
  rw [Real.dist_eq,abs_lt]
  exact ⟨by linarith,by linarith⟩
