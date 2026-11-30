-- Prove2me | solution 1 for abs_helmSymb_ge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:47:51.536562+00:00
-- url     : https://prove2.me/submissions/af2fd0ba-f694-4e2a-a4c6-ff4765ad1d62

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform ContDiff ENNReal SchwartzMap
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution {k : ℝ} (hk : 0 < k) (ξ : ℂ) :
    2 * π * k * |‖ξ‖ - k / (2 * π)| ≤ |helmSymb k ξ| := by
  have hp := Real.pi_pos
  have e : helmSymb k ξ = (2 * π * (‖ξ‖ - k / (2 * π))) * (2 * π * ‖ξ‖ + k) := by
    unfold helmSymb; field_simp; ring
  rw [e, abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * π),
    abs_of_pos (by positivity : 0 < 2 * π * ‖ξ‖ + k)]
  have : k ≤ 2 * π * ‖ξ‖ + k := by have := norm_nonneg ξ; nlinarith
  have h0 := abs_nonneg (‖ξ‖ - k / (2 * π))
  have := mul_le_mul_of_nonneg_left this (mul_nonneg (by positivity : (0:ℝ) ≤ 2 * π) h0)
  linarith
