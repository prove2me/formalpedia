-- Prove2me | solution 1 for norm_reflA_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:06:38.887909+00:00
-- url     : https://prove2.me/submissions/6fdaf6e8-844f-4265-b6e1-735981eb6b91

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate
theorem _root_.solution {ρ : ℝ} (hρ : 0 ≤ ρ) (η : ℂ) : ‖reflA ρ η‖ ≤ ρ := by
  unfold reflA
  split_ifs with h
  · simpa using h
  · simpa using hρ
