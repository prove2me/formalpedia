-- Prove2me | Theorems.hex_06.hex_5d.Thm_ThreeFlow_Inst_forty_z
-- name    : ThreeFlow.Inst.forty_z
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:29:32.576187+00:00
-- url     : https://prove2.me/theorems/065da966-c0a4-5bae-b279-fd2b655f4782
-- title:
--   Inst: forty z
-- statement:
--   The Inst construction uses the forty z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L126-L126
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L126-L126

module
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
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

theorem ThreeFlow.Inst.forty_z : (I.forty u p1 q1 b1 p2 q2 b2).z = I.z := by sorry

attribute [defeq] ThreeFlow.Inst.forty_z
