-- Prove2me | solution 1 for RoughSurfaceScattering.halfplane_green_limit
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-27T14:17:50.16958+00:00
-- url     : https://prove2.me/submissions/1f7c8041-d145-4939-b2bb-333bf38af29d

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic
import Theorems.hex_11.hex_f0.Thm_RoughSurfaceScattering_halfdisc_green_identity
import Theorems.hex_4e.hex_23.Thm_RoughSurfaceScattering_halfdisc_arc_vanish

open MeasureTheory Metric Filter Topology
open RoughSurfaceScattering

theorem solution (k : ℝ) (hk : 0 < k) (h : ℝ) (z : R2) (hz : h < z 1)
    (v : R2 → ℂ) (hv : ContDiffOn ℝ 2 v {x | x 1 < z 1})
    (hH : IsHelmholtzOn {x | x 1 < z 1} k v)
    (hdec : ∃ C : ℝ, ∀ x : R2, x 1 ≤ h → 1 ≤ ‖x - z‖ →
      ‖v x‖ ≤ C * ‖x - z‖ ^ (-(1 / 2 : ℝ)) ∧
      ‖fderiv ℝ v x‖ ≤ C * ‖x - z‖ ^ (-(1 / 2 : ℝ)) ∧
      ‖fderiv ℝ v x (‖x - z‖⁻¹ • (x - z)) - Complex.I * k * v x‖ ≤ C * ‖x - z‖ ^ (-(3 / 2 : ℝ))) :
    ∀ x ∈ Uminus h, Filter.Tendsto (fun R : ℝ => -2 * ∫ t in (-R)..R, dPhi_dy2 k x (pt t h) * v (pt t h))
      Filter.atTop (nhds (v x)) := by
  intro x hx
  have hA := halfdisc_arc_vanish k hk h z hz v hv hH hdec x hx
  have hid := halfdisc_green_identity k hk h z hz v hv hH x hx
  have := (tendsto_const_nhds (x := v x)).sub hA
  rw [sub_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop ‖x - pt 0 h‖] with R hR
  rw [hid R hR]
  ring
