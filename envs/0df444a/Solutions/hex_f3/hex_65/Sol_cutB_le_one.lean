-- Prove2me | solution 1 for cutB_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:35:59.951344+00:00
-- url     : https://prove2.me/submissions/78d48a2c-1227-43df-a517-0da4ba96dac5

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
theorem _root_.solution (t : ℝ) (z : ℂ) : cutB t z ≤ 1 := Real.smoothTransition.le_one _
