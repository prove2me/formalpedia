-- Prove2me | solution 2 for div_le_div_of_le_of_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:44:25.84919+00:00
-- url     : https://prove2.me/submissions/699fe2de-aeec-4f87-a8e2-fb9480f5ef1a

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
variable {R0 : ℝ} {G : ℂ → ℂ}
theorem _root_.solution {a b c d : ENNReal} (h1 : a ≤ b) (h2 : c = d) : a / c ≤ b / d := by
  rw [h2]; exact ENNReal.div_le_div_right h1 _
