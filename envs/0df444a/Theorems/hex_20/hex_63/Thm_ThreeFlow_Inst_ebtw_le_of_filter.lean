-- Prove2me | Theorems.hex_20.hex_63.Thm_ThreeFlow_Inst_ebtw_le_of_filter
-- name    : ThreeFlow.Inst.ebtw_le_of_filter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:31:26.739429+00:00
-- url     : https://prove2.me/theorems/2063ba06-a326-5c04-825b-c1fe2a6beb28
-- title:
--   Inst: ebtw le of filter
-- statement:
--   The Inst construction uses the ebtw le of filter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L465-L482
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L465-L482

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

theorem ThreeFlow.Inst.ebtw_le_of_filter (M : MG V E) {u : V} {Y : Finset V} (huY : u ∉ Y) (F : Finset E)
    (hF : ∀ e ∈ M.cut {u}, other M u e ∈ Y → e ∈ F) : ebtw M {u} Y ≤ F.card := by sorry
