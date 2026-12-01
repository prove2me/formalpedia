-- Prove2me | Theorems.hex_1d.hex_5d.Thm_ThreeFlow_Inst_typeP_not_typeN
-- name    : ThreeFlow.Inst.typeP_not_typeN
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:46:57.471991+00:00
-- url     : https://prove2.me/theorems/1d5df6dc-f3fb-58c6-95e2-283c38fd776b
-- title:
--   Inst: type P not type N
-- statement:
--   The Inst construction uses the type P not type N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowStuck.lean#L239-L241
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowStuck.lean#L239-L241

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

theorem ThreeFlow.Inst.typeP_not_typeN {d : ℕ} {b : ZMod 3} (hP : TypeP d b) (hN : TypeN d b) : False := by sorry
