-- Prove2me | Theorems.hex_17.hex_7e.Thm_ThreeFlow_roomy_of_cutOK
-- name    : ThreeFlow.roomy_of_cutOK
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:00:51.187372+00:00
-- url     : https://prove2.me/theorems/177e87bd-885a-575a-815c-3ba64666954c
-- title:
--   Three Flow: roomy of cut OK
-- statement:
--   The Three Flow construction uses the roomy of cut OK property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowInst.lean#L113-L129
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowInst.lean#L113-L129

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

theorem ThreeFlow.roomy_of_cutOK {d : ℕ} {b : ZMod 3} (h : CutOK d b) (h' : ¬ RootOK d (-b)) : Roomy d b := by sorry
