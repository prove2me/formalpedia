-- Prove2me | Theorems.hex_46.hex_41.Thm_ThreeFlow_Inst_typeN_neg
-- name    : ThreeFlow.Inst.typeN_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:47:07.478765+00:00
-- url     : https://prove2.me/theorems/46416c08-af3b-5070-82ef-0a6abc22f915
-- title:
--   Inst: type N neg
-- statement:
--   The Inst construction uses the type N neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowStuck.lean#L243-L247
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowStuck.lean#L243-L247

module
public import Definitions.hex_bc.hex_6e.Def_ThreeFlowLib_ThreeFlowFive
public import Definitions.hex_bb.hex_76.Def_ThreeFlowLib_ThreeFlowStuck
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

theorem ThreeFlow.Inst.typeN_neg {d : ℕ} {b : ZMod 3} (h : TypeN d b) : TypeP d (-b) := by sorry
