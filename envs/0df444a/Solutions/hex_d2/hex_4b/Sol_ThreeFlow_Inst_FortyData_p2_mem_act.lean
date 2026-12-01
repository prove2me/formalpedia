-- Prove2me | solution 1 for ThreeFlow.Inst.FortyData.p2_mem_act
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:32:26.273436+00:00
-- url     : https://prove2.me/submissions/2f6ba67f-ce6a-48d9-a031-3b44656f6d9b

module
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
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
theorem _root_.solution : p2 ∈ (I.forty u p1 q1 b1 p2 q2 b2).M.act := hF.h2.ends_lift.1
end ThreeFlow.Inst.FortyData
