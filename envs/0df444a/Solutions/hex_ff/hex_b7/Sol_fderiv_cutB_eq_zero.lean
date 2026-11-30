-- Prove2me | solution 1 for fderiv_cutB_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:42:34.547571+00:00
-- url     : https://prove2.me/submissions/a2f5acc9-2d5b-4c70-b9b8-09c2197e4624

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_2b.hex_f7.Thm_IsHelmholtzOn_sub
public import Theorems.hex_0b.hex_5f.Thm_cutB_eq_zero
public import Theorems.hex_6d.hex_41.Thm_cutB_eq_one

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
theorem _root_.solution {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : z ∉ annLayer t) :
    fderiv ℝ (cutB t) z = 0 := by
  have hc : Continuous fun y : ℂ => 1 - ‖y‖ ^ 2 := continuous_const.sub (continuous_norm.pow 2)
  simp only [annLayer, mem_setOf_eq, not_and_or, not_le] at hz
  rcases hz with h | h
  · have hev : cutB t =ᶠ[𝓝 z] fun _ => 1 := by
      filter_upwards [(isOpen_lt continuous_const hc).mem_nhds
        (show 2 * t < 1 - ‖z‖ ^ 2 by linarith)] with y hy
      exact cutB_eq_one ht (le_of_lt hy)
    rw [hev.fderiv_eq]; simp
  · have hev : cutB t =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [(isOpen_lt hc continuous_const).mem_nhds
        (show 1 - ‖z‖ ^ 2 < t by linarith)] with y hy
      exact cutB_eq_zero ht (le_of_lt hy)
    rw [hev.fderiv_eq]; simp
