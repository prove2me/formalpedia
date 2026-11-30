-- Prove2me | solution 1 for rungeBump0_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:59:02.992131+00:00
-- url     : https://prove2.me/submissions/789ccfa0-1d3d-45aa-b977-442dbcaa64c3

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate Convolution ContDiff
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {ρ1 : ℝ} (hρ1 : 0 < ρ1) {r : ℝ} (hr : ρ1 ≤ r) : rungeBump0 ρ1 r = 0 := by
  unfold rungeBump0
  apply Real.smoothTransition.zero_of_nonpos
  have h1 : ρ1 ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hρ1.le hr 2
  have h2 : 1 ≤ r ^ 2 / ρ1 ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
  linarith
