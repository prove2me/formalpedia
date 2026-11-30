-- Prove2me | solution 1 for norm_coefOf_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:25:42.612841+00:00
-- url     : https://prove2.me/submissions/359c9524-e8e6-4d23-8c54-0700eb9aa6b7

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_4a.hex_f2.Thm_norm_opX_le
public import Theorems.hex_e0.hex_f9.Thm_norm_opY_le


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology Asymptotics
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution (d : ℂ) : ‖coefOf k d‖ ≤ 2 * |k| * ‖d‖ := by
  unfold coefOf
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]
  have h1 := Complex.abs_re_le_norm d
  have h2 := Complex.abs_im_le_norm d
  have h3 := norm_opX_le k
  have h4 := norm_opY_le k
  calc |d.re| * ‖opX k‖ + |d.im| * ‖opY k‖
      ≤ ‖d‖ * |k| + ‖d‖ * |k| := by gcongr
    _ = 2 * |k| * ‖d‖ := by ring
