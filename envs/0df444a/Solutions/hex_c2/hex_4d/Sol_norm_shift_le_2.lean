-- Prove2me | solution 2 for norm_shift_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:12:40.775299+00:00
-- url     : https://prove2.me/submissions/9fcf6a81-0e15-4bce-8aab-bdbed83df09d

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open MeasureTheory Set Real Metric Complex Filter Topology
variable {G : ℂ → ℂ} (k : ℝ)
theorem _root_.solution : ‖shift‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _
