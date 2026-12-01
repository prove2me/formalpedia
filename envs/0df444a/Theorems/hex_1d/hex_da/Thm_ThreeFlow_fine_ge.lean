-- Prove2me | Theorems.hex_1d.hex_da.Thm_ThreeFlow_fine_ge
-- name    : ThreeFlow.fine_ge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:43:03.748351+00:00
-- url     : https://prove2.me/theorems/1ddaeefe-d5f4-525f-9d77-962a3dafeb1f
-- title:
--   Three Flow: fine ge
-- statement:
--   The Three Flow construction uses the fine ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFive.lean#L80-L82
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFive.lean#L80-L82

module
public import Definitions.hex_54.hex_1a.Def_ThreeFlowLib_ThreeFlowSix
public import Definitions.hex_bc.hex_6e.Def_ThreeFlowLib_ThreeFlowFive
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow

theorem ThreeFlow.fine_ge {d : ℕ} {b : ZMod 3} (h : Fine d b) : 5 ≤ d := by sorry
