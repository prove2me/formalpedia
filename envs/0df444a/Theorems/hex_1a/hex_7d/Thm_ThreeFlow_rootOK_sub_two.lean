-- Prove2me | Theorems.hex_1a.hex_7d.Thm_ThreeFlow_rootOK_sub_two
-- name    : ThreeFlow.rootOK_sub_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:01:08.413465+00:00
-- url     : https://prove2.me/theorems/1a7dcb76-753c-5f57-a9e8-ddaddc55e402
-- title:
--   Three Flow: root OK sub two
-- statement:
--   The Three Flow construction uses the root OK sub two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowInst.lean#L161-L162
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowInst.lean#L161-L162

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

theorem ThreeFlow.rootOK_sub_two {d : ℕ} {b : ZMod 3} (h : RootOK d b) : RootOK (d - 2) b := by sorry
