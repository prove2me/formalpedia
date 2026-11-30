-- Prove2me | solution 1 for abs_logReg_sub_log_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:58:37.710809+00:00
-- url     : https://prove2.me/submissions/8596daae-af57-4e20-b856-de218dc20f50

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace
theorem _root_.solution {ε : ℝ} (hε : 0 < ε) {y : ℂ} (hy : y ≠ 0) :
    |logReg ε y - Real.log ‖y‖| ≤ ε / ‖y‖ := by
  have hn : 0 < ‖y‖ := norm_pos_iff.2 hy
  unfold logReg
  have hlog : Real.log ‖y‖ = Real.log (‖y‖ ^ 2) / 2 := by
    rw [Real.log_pow]; push_cast; ring
  rw [hlog, ← sub_div, ← Real.log_div (by positivity) (by positivity)]
  have hq : (‖y‖ ^ 2 + ε ^ 2) / ‖y‖ ^ 2 = 1 + (ε / ‖y‖) ^ 2 := by field_simp
  rw [hq, abs_of_nonneg (by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + (ε / ‖y‖) ^ 2 by nlinarith [sq_nonneg (ε/‖y‖)])
    positivity)]
  have ht : 0 ≤ ε / ‖y‖ := by positivity
  have key : Real.log (1 + (ε / ‖y‖) ^ 2) ≤ 2 * (ε / ‖y‖) := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + (ε / ‖y‖) ^ 2 by positivity)
    have h2 : (ε / ‖y‖) ^ 2 ≤ 2 * (ε / ‖y‖) ∨ 2 * (ε / ‖y‖) < (ε / ‖y‖) ^ 2 := le_or_gt _ _
    rcases h2 with h2 | h2
    · linarith
    · -- for large `t`, use `log (1 + t²) ≤ 2 log (1 + t) ≤ 2 t`
      have h3 : 1 + (ε / ‖y‖) ^ 2 ≤ (1 + ε / ‖y‖) ^ 2 := by nlinarith
      have h4 := Real.log_le_log (by positivity) h3
      rw [Real.log_pow] at h4
      have h5 := Real.log_le_sub_one_of_pos (show 0 < 1 + ε / ‖y‖ by positivity)
      push_cast at h4
      linarith
  linarith
