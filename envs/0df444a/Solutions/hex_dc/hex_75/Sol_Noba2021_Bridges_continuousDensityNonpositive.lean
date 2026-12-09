-- Prove2me | solution 1 for Noba2021.Bridges.continuousDensityNonpositive
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:24:37.513403+00:00
-- url     : https://prove2.me/submissions/a141813f-fbd1-44f8-8a00-bbdf1e90544a

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped Topology
set_option autoImplicit false

theorem solution (d e : ℝ → ℝ) (a : ℝ) (hD : DensityOn d e (Ioi 0))
    (hAnti : AntitoneOn d (Ioi 0)) (hc : ContinuousOn e (Ioo 0 a)) :
    ∀ x∈Ioo 0 a, e x≤0 := by
  intro x hx
  by_contra! h
  have HC : ContinuousAt e x := (hc x hx).continuousAt (isOpen_Ioo.mem_nhds hx)
  have he : {z : ℝ | e x/2<e z}∈𝓝 x :=
    continuousAt_const.eventually_lt HC (by linarith)
  obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.mp he
  let y := x+r/2
  have hxy : x<y := by unfold y; linarith
  have hY : 0<y := hx.1.trans hxy
  obtain ⟨hi,hD'⟩ := hD.2.2 x hx.1 y hY hxy.le
  have hB (z : ℝ) (hz : z∈Icc x y) : e x/2 ≤ e z := by
    have H : z∈Metric.ball x r := by
      rw [Metric.mem_ball,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hz.1)]
      have hh := hz.2
      unfold y at hh
      linarith
    exact (hR H).le
  have HH := intervalIntegral.integral_mono_on hxy.le (intervalIntegrable_const (c:=e x/2)) hi hB
  have H0 : (∫ z in x..y, e z)>0 := by
    refine lt_of_lt_of_le ?_ HH
    rw [intervalIntegral.integral_const,smul_eq_mul]
    exact mul_pos (sub_pos.mpr hxy) (by linarith)
  have H₁ := hAnti hx.1 hY hxy.le
  linarith
