-- Prove2me | solution 1 for norm_gradKer
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:57:07.199272+00:00
-- url     : https://prove2.me/submissions/5bbcd9b9-63ca-4a5a-beea-ce6db0fb0e11

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace
theorem _root_.solution (y : ℂ) : ‖gradKer y‖ = ‖y‖⁻¹ := by
  unfold gradKer
  rw [norm_smul, innerSL_apply_norm, norm_inv, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  by_cases h : y = 0
  · simp [h]
  · field_simp
