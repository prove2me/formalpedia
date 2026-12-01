-- Prove2me | Theorems.hex_45.hex_55.Thm_ThreeFlow_Inst_d_W
-- name    : ThreeFlow.Inst.d_W
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:31:23.292809+00:00
-- url     : https://prove2.me/theorems/4555b8e5-626a-51ae-8d8c-cce01d883796
-- title:
--   Inst: d W
-- statement:
--   The Inst construction uses the d W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L455-L456
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L455-L456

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
variable {I : Inst V E}

theorem ThreeFlow.Inst.d_W (hI : I.Good) : I.d I.W = I.d {I.z} := by sorry
