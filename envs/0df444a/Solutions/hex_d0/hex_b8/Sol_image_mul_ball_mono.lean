-- Prove2me | solution 1 for image_mul_ball_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:25:09.60072+00:00
-- url     : https://prove2.me/submissions/f5c58f31-5c9f-4e63-983a-3a6b7a731d86

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Real Metric
theorem _root_.solution {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (fun z : ℂ => (a : ℂ) * z) '' ball 0 1 ⊆ (fun z : ℂ => (b : ℂ) * z) '' ball 0 1 := by
  rintro _ ⟨w, hw, rfl⟩
  have hb : 0 < b := ha.trans_le hab
  refine ⟨((a / b : ℝ) : ℂ) * w, ?_, ?_⟩
  · rw [mem_ball, dist_zero_right] at hw ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos ha hb)]
    calc a / b * ‖w‖ ≤ 1 * ‖w‖ := by gcongr; exact div_le_one_of_le₀ hab hb.le
      _ < 1 := by linarith
  · have : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
    simp only
    push_cast
    field_simp
