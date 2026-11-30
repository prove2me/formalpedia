-- Prove2me | solution 1 for measurable_one_fun
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:17:55.710755+00:00
-- url     : https://prove2.me/submissions/475094c7-fd2c-408a-92d4-8b25084da5bb

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate InnerProductSpace
variable {a : ℂ → ℝ} {A : ℝ}
theorem _root_.solution : Measurable (fun _ : ℂ => (1 : ℝ)) := measurable_const
