-- Prove2me | Theorems.hex_06.hex_68.Thm_ThreeFlow_Inst_EdgeUV_move_ends
-- name    : ThreeFlow.Inst.EdgeUV.move_ends
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:18:56.182675+00:00
-- url     : https://prove2.me/theorems/06683423-f55f-5a52-a738-8448299385b8
-- title:
--   Edge UV: move ends
-- statement:
--   The Edge UV construction uses the move ends property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowMove.lean#L83-L91
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowMove.lean#L83-L91

module
public import Definitions.hex_81.hex_90.Def_ThreeFlowLib_ThreeFlowTight
public import Definitions.hex_a5.hex_5c.Def_ThreeFlowLib_ThreeFlowMove
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
variable {I : Inst V E} {e : E} {u v : V} {s : ZMod 3}

theorem ThreeFlow.Inst.EdgeUV.move_ends (h : EdgeUV I e u v) :
    ((moveEnd I.M e u I.z).src e = I.z ∧ (moveEnd I.M e u I.z).tgt e = v) ∨
      ((moveEnd I.M e u I.z).src e = v ∧ (moveEnd I.M e u I.z).tgt e = I.z) := by sorry
