-- Prove2me | Theorems.hex_2e.hex_29.Thm_ThreeFlow_Inst_Ends_mem_S
-- name    : ThreeFlow.Inst.Ends.mem_S
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:30:02.903975+00:00
-- url     : https://prove2.me/theorems/2e29efdc-2d00-5ad8-83f5-2082dff17ca3
-- title:
--   Ends: mem S
-- statement:
--   The Ends construction uses the mem S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L128-L132
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L128-L132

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
variable {I : Inst V E} {u a1 b1 a2 b2 : V} {p1 q1 p2 q2 : E}

theorem ThreeFlow.Inst.Ends.mem_S (hI : I.Good) {e : E} {x y : V} (h : Ends I.M e x y) : x ∈ I.S ∧ y ∈ I.S := by sorry
