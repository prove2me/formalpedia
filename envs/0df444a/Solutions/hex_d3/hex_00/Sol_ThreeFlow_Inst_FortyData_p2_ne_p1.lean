-- Prove2me | solution 1 for ThreeFlow.Inst.FortyData.p2_ne_p1
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:30:41.127157+00:00
-- url     : https://prove2.me/submissions/22b21fc4-b789-4024-ac98-7d452808bc2b

module
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
public import Theorems.hex_8b.hex_39.Thm_ThreeFlow_Ends_eq_or_eq
public import Theorems.hex_f4.hex_4e.Thm_ThreeFlow_PairData_ends_lift


set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
variable {I : Inst V E} {u a1 b1 a2 b2 : V} {p1 q1 p2 q2 : E}
open ThreeFlow.Inst.FortyData
variable (hF : FortyData I u p1 q1 a1 b1 p2 q2 a2 b2)
include hF
namespace ThreeFlow.Inst.FortyData
theorem _root_.solution : p2 ≠ p1 := by
  rintro rfl
  rcases hF.h1.ends_lift.eq_or_eq hF.h2.hp with h | h
  · exact hF.h1.hua h
  · exact hF.h1.hub h
end ThreeFlow.Inst.FortyData
