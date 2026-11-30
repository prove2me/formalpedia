-- Prove2me | solution 1 for one_add_pow_five_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:47:21.531113+00:00
-- url     : https://prove2.me/submissions/2e89333a-2f2c-4ebb-8267-bea7be01f164

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate FourierTransform ContDiff ENNReal SchwartzMap
open MeasureTheory Set Real Metric Complex Filter Topology
theorem _root_.solution (t : ℝ) (ht : 0 ≤ t) : (1 + t) ^ 5 ≤ 32 * (1 + t ^ 5) := by
  rcases le_total t 1 with h | h
  · have : (1 + t) ^ 5 ≤ 2 ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
    nlinarith [pow_nonneg ht 5]
  · have : (1 + t) ^ 5 ≤ (2 * t) ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
    nlinarith [pow_nonneg ht 5]
