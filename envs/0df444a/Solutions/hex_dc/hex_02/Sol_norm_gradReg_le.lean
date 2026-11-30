-- Prove2me | solution 1 for norm_gradReg_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:04:00.097689+00:00
-- url     : https://prove2.me/submissions/422fb6ee-32d4-4ed5-b636-ad4c19ce15c4

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace
theorem _root_.solution {ε : ℝ} (hε : 0 < ε) (y : ℂ) : ‖gradReg ε y‖ ≤ 1 / ε := by
  unfold gradReg
  rw [norm_smul, innerSL_apply_norm, norm_inv, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < ‖y‖ ^ 2 + ε ^ 2)]
  rw [inv_mul_le_iff₀ (by positivity), mul_one_div, le_div_iff₀ hε]
  nlinarith [sq_nonneg (‖y‖ - ε), norm_nonneg y]
