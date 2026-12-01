-- Prove2me | Theorems.hex_30.hex_c9.Thm_ThreeFlow_cutOK_add_one
-- name    : ThreeFlow.cutOK_add_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:01:04.835692+00:00
-- url     : https://prove2.me/theorems/30c996a2-3ad4-5ca0-bbe1-b161d7da0701
-- title:
--   Three Flow: cut OK add one
-- statement:
--   The Three Flow construction uses the cut OK add one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowInst.lean#L147-L152
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowInst.lean#L147-L152

module
public import Definitions.hex_a1.hex_45.Def_ThreeFlowLib_ThreeFlowDefs
public import Definitions.hex_cb.hex_e2.Def_ThreeFlowLib_ThreeFlowInst
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow

theorem ThreeFlow.cutOK_add_one {d : ℕ} {b c : ZMod 3} (h : CutOK d b) (hc : c ≠ 0) :
    CutOK (d + 1) (b + c) := by sorry
