-- Prove2me | solution 2 for measurable_one_fun
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:41:26.443641+00:00
-- url     : https://prove2.me/submissions/0f2cd58e-731d-4b90-ba33-56867ae3b802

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
theorem solution : Measurable (fun _ : ℂ => (1 : ℝ)) := by 
  first | fun_prop | measurability | exact measurable_const | exact measurable_id | exact aemeasurable_const
