-- Prove2me | Theorems.hex_04.hex_14.Thm_ThreeFlow_Inst_W_eq_sdiff
-- name    : ThreeFlow.Inst.W_eq_sdiff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:31:17.403806+00:00
-- url     : https://prove2.me/theorems/04149e05-54ad-527b-aa13-4ff48367f4f5
-- title:
--   Inst: W eq sdiff
-- statement:
--   The Inst construction uses the W eq sdiff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L450-L450
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L450-L450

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

theorem ThreeFlow.Inst.W_eq_sdiff (I : Inst V E) : I.W = I.S \ {I.z} := by sorry
