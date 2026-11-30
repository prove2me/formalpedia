-- Prove2me | solution 1 for norm_clm_le_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:41:15.007203+00:00
-- url     : https://prove2.me/submissions/fc7eeb68-2eed-49e4-8315-93c70c7207b2

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (L : ℂ →L[ℝ] ℂ) {e : ℂ} (he : ‖e‖ = 1) : ‖L‖ ≤ ‖L e‖ + ‖L (e * I)‖ := by
  refine L.opNorm_le_bound (by positivity) fun w => ?_
  have he0 : e ≠ 0 := by rintro rfl; simp at he
  set q := w / e
  have hw : w = q.re • e + q.im • (e * I) := by
    have : w = q * e := by simp [q, he0]
    rw [this]
    apply Complex.ext
    · simp; ring
    · simp
  have hq : ‖q‖ = ‖w‖ := by simp [q, he]
  calc ‖L w‖ = ‖q.re • L e + q.im • L (e * I)‖ := by
        conv_lhs => rw [hw]
        rw [map_add, map_smul, map_smul]
    _ ≤ |q.re| * ‖L e‖ + |q.im| * ‖L (e * I)‖ := by
        refine (norm_add_le _ _).trans ?_; rw [norm_smul, norm_smul]; simp
    _ ≤ ‖q‖ * ‖L e‖ + ‖q‖ * ‖L (e * I)‖ := by
        gcongr
        · exact Complex.abs_re_le_norm q
        · exact Complex.abs_im_le_norm q
    _ = (‖L e‖ + ‖L (e * I)‖) * ‖w‖ := by rw [hq]; ring
