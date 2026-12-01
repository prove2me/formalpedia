-- Prove2me | Theorems.hex_33.hex_97.Thm_ThreeFlow_Inst_cutOK_neg
-- name    : ThreeFlow.Inst.cutOK_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:46:36.595529+00:00
-- url     : https://prove2.me/theorems/339702ef-09c2-580d-90fb-88270589d885
-- title:
--   Inst: cut OK neg
-- statement:
--   The Inst construction uses the cut OK neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowStuck.lean#L177-L178
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowStuck.lean#L177-L178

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

theorem ThreeFlow.Inst.cutOK_neg {d : ℕ} {b : ZMod 3} : CutOK d (-b) ↔ CutOK d b := by sorry
