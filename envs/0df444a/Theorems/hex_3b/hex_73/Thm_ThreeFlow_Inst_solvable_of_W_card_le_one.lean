-- Prove2me | Theorems.hex_3b.hex_73.Thm_ThreeFlow_Inst_solvable_of_W_card_le_one
-- name    : ThreeFlow.Inst.solvable_of_W_card_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:09:48.831565+00:00
-- url     : https://prove2.me/theorems/3b732799-e47f-5879-9de0-47112f587cf9
-- title:
--   Inst: solvable of W card le one
-- statement:
--   Instances with at most one non-root live vertex are solvable.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowDelete.lean#L116-L156
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowDelete.lean#L116-L156

module
public import Definitions.hex_5d.hex_70.Def_ThreeFlowLib_ThreeFlowCut
public import Definitions.hex_f9.hex_c9.Def_ThreeFlowLib_ThreeFlowDelete
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst

theorem ThreeFlow.Inst.solvable_of_W_card_le_one (I : Inst V E) (hI : I.Good) (hW : I.W.card ≤ 1) :
    I.Solvable := by sorry
