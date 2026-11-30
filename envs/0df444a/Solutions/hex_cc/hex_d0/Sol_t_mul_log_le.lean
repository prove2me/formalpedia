-- Prove2me | solution 1 for t_mul_log_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:55:35.177505+00:00
-- url     : https://prove2.me/submissions/028c8416-9c91-4b25-8d96-ef29c24dea67

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
theorem _root_.solution {t R : ℝ} (ht : t ∈ Ioo 0 R) : |t * Real.log t| ≤ 1 + R * R := by
  rcases le_or_gt t 1 with h1 | h1
  · have := Real.abs_log_mul_self_lt t ht.1 h1
    rw [mul_comm]; nlinarith [mul_self_nonneg R]
  · have hl : 0 ≤ Real.log t := Real.log_nonneg h1.le
    have hl' : Real.log t ≤ t := (Real.log_le_sub_one_of_pos ht.1).trans (by linarith)
    rw [abs_of_nonneg (by positivity)]
    nlinarith [ht.2, mul_le_mul_of_nonneg_left hl' ht.1.le]
