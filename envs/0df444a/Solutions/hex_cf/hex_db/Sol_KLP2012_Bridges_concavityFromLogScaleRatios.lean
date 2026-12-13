-- Prove2me | solution 1 for KLP2012.Bridges.concavityFromLogScaleRatios
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T16:44:07.602971+00:00
-- url     : https://prove2.me/submissions/07cdac9d-4f55-4df5-81bd-71c97c0ab7d7

import Mathlib
open Set Filter
open scoped Topology
noncomputable section

theorem solution (W : ℝ → ℝ) (hp : ∀ x>0,0<W x)
    (hd : ∀ x>0,DifferentiableAt ℝ W x)
    (hRat : ∀ h>0,MonotoneOn (fun x=>W x/W (x+h)) (Ioi 0)) :
    ConcaveOn ℝ (Ioi 0) (fun x=>Real.log (W x)) := by
  let G (x : ℝ) := Real.log (W x)
  have hG (x : ℝ) (hx : 0<x) : DifferentiableAt ℝ G x := (hd x hx).log (hp x hx).ne'
  have hA : AntitoneOn (deriv G) (Ioi 0) := by
    intro x hx y hy hxy
    let D (a h : ℝ) := h⁻¹*(G (a+h)-G a)
    have hSlope (a : ℝ) (ha : 0<a) : Tendsto (D a) (𝓝[>] (0:ℝ)) (𝓝 (deriv G a)) := by
      simpa only [D,smul_eq_mul] using (hG a ha).hasDerivAt.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0)
    apply le_of_tendsto_of_tendsto (hSlope y hy) (hSlope x hx)
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0:ℝ))] with h hh
    have h' : 0<h := hh
    have H := hRat h h' hx hy hxy
    have hL := Real.log_le_log (div_pos (hp x hx) (hp (x+h) (add_pos hx h'))) H
    rw [Real.log_div (hp x hx).ne' (hp (x+h) (add_pos hx h')).ne',
      Real.log_div (hp y hy).ne' (hp (y+h) (add_pos hy h')).ne'] at hL
    exact mul_le_mul_of_nonneg_left (by dsimp only [G];linarith [hL]) (inv_nonneg.mpr h'.le)
  apply AntitoneOn.concaveOn_of_deriv (convex_Ioi 0)
  · exact fun x hx=>(hG x hx).continuousAt.continuousWithinAt
  · rw [isOpen_Ioi.interior_eq]
    exact fun x hx=>(hG x hx).differentiableWithinAt
  · simpa only [isOpen_Ioi.interior_eq] using hA
