-- Prove2me | solution 1 for norm_shift_le
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-29T17:57:12.817724+00:00
-- url     : https://prove2.me/submissions/c25a084e-7cd8-47df-a265-23af5000139d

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

theorem solution : ‖shift‖ ≤ 1 := by
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _
