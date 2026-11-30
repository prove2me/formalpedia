-- Prove2me | solution 1 for norm_log_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:40:46.029812+00:00
-- url     : https://prove2.me/submissions/90d137f2-9041-4f09-ace3-fa8957b068f3

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
variable {G : ℂ → ℝ} {a : ℂ → ℂ} {A r : ℝ} {c : ℂ}
theorem _root_.solution {z : ℂ} {m : ℝ} (hm : 0 < m) (hz1 : m ≤ ‖z‖) (hz2 : ‖z‖ ≤ 2) :
    ‖Complex.log z‖ ≤ |Real.log m| + 1 + π := by
  have hz0 : z ≠ 0 := by
    intro h; rw [h, norm_zero] at hz1; linarith
  calc ‖Complex.log z‖ ≤ |(Complex.log z).re| + |(Complex.log z).im| := Complex.norm_le_abs_re_add_abs_im _
    _ ≤ (|Real.log m| + 1) + π := by
        refine add_le_add ?_ ?_
        · rw [Complex.log_re]
          rcases le_or_gt 1 ‖z‖ with h | h
          · rw [abs_of_nonneg (Real.log_nonneg h)]
            have := Real.log_le_sub_one_of_pos (show 0 < ‖z‖ by positivity)
            linarith [abs_nonneg (Real.log m)]
          · rw [abs_of_neg (Real.log_neg (by positivity) h)]
            have := Real.log_le_log hm hz1
            have : -Real.log m ≤ |Real.log m| := neg_le_abs _
            linarith
        · rw [Complex.log_im]; exact Complex.abs_arg_le_pi z
    _ = _ := by ring
