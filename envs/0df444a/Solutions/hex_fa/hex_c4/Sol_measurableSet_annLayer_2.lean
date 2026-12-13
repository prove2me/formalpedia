-- Prove2me | solution 2 for measurableSet_annLayer
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:25:46.143674+00:00
-- url     : https://prove2.me/submissions/928cf972-e320-4f9d-80da-0beb9d5264e9

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
theorem solution (t : ℝ) : MeasurableSet (annLayer t) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold annLayer; first | fun_prop | continuity | measurability | simp_all | aesop)
