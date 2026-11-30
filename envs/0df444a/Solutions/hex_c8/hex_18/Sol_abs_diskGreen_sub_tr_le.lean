-- Prove2me | solution 1 for abs_diskGreen_sub_tr_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:09:20.432148+00:00
-- url     : https://prove2.me/submissions/d6ce7715-14ca-4a7d-b578-37c76420a20d

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_41.hex_3a.Thm_abs_log_sub_logTr_le

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
theorem _root_.solution {t : ℝ} (ht1 : t ≤ 1) {w η : ℂ} (hw : ‖w‖ ≤ 1) (hη : ‖η‖ ≤ 1)
    (hne : w ≠ η) :
    |diskGreen w η - diskGreenTr t w η| ≤ (ball w t).indicator (fun η => |Real.log ‖w - η‖| / π) η := by
  have hx : 0 < ‖w - η‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have hxy := norm_sub_le_norm_one_sub_conj_mul hw hη
  have hy : 0 < ‖1 - conj η * w‖ := hx.trans_le hxy
  have e : diskGreen w η - diskGreenTr t w η =
      ((Real.log ‖1 - conj η * w‖ - logTr t ‖1 - conj η * w‖) -
        (Real.log ‖w - η‖ - logTr t ‖w - η‖)) / (2 * π) := by
    unfold diskGreen diskGreenTr; ring
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
  have h1 := abs_log_sub_logTr_le hy ht1
  have h2 := abs_log_sub_logTr_le hx ht1
  by_cases hxt : ‖w - η‖ < t
  · have hmem : η ∈ ball w t := by rw [mem_ball, dist_comm, dist_eq_norm]; exact hxt
    rw [indicator_of_mem hmem, if_pos hxt] at *
    have h3 : |Real.log ‖1 - conj η * w‖ - logTr t ‖1 - conj η * w‖| ≤ |Real.log ‖w - η‖| := by
      refine h1.trans ?_
      split_ifs with hyt
      · have hy1 : ‖1 - conj η * w‖ < 1 := hyt.trans_le ht1
        rw [abs_of_nonpos (Real.log_nonpos hy.le hy1.le),
          abs_of_nonpos (Real.log_nonpos hx.le (hxy.trans hy1.le))]
        linarith [Real.log_le_log hx hxy]
      · exact abs_nonneg _
    rw [div_le_div_iff₀ (by positivity) pi_pos]
    have := abs_sub (Real.log ‖1 - conj η * w‖ - logTr t ‖1 - conj η * w‖)
      (Real.log ‖w - η‖ - logTr t ‖w - η‖)
    nlinarith [pi_pos, abs_nonneg (Real.log ‖w - η‖)]
  · have hmem : η ∉ ball w t := by rw [mem_ball, dist_comm, dist_eq_norm]; exact hxt
    rw [indicator_of_notMem hmem, if_neg hxt] at *
    have hyt : ¬ ‖1 - conj η * w‖ < t := fun h => hxt (hxy.trans_lt h)
    rw [if_neg hyt] at h1
    have a1 := abs_nonpos_iff.1 h1
    have a2 := abs_nonpos_iff.1 h2
    rw [a1, a2]; simp
