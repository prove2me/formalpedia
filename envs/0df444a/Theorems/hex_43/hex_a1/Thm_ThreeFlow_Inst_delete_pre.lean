-- Prove2me | Theorems.hex_43.hex_a1.Thm_ThreeFlow_Inst_delete_pre
-- name    : ThreeFlow.Inst.delete_pre
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:33:32.491143+00:00
-- url     : https://prove2.me/theorems/43a112e3-f361-50ca-a388-7878612fba35
-- title:
--   Inst: delete pre
-- statement:
--   The Inst construction uses the delete pre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFlip.lean#L51-L61
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFlip.lean#L51-L61

module
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
public import Definitions.hex_f4.hex_ed.Def_ThreeFlowLib_ThreeFlowFlip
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

theorem ThreeFlow.Inst.delete_pre (hI : I.Pre) {e : E} {s : ZMod 3} (hsD : e ∈ I.M.cut {I.z} → s = I.D e) :
    (I.delete e s).Pre := by sorry
