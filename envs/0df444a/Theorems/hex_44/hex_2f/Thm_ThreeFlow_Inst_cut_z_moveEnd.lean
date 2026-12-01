-- Prove2me | Theorems.hex_44.hex_2f.Thm_ThreeFlow_Inst_cut_z_moveEnd
-- name    : ThreeFlow.Inst.cut_z_moveEnd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:18:55.715602+00:00
-- url     : https://prove2.me/theorems/442f4680-9389-5b3d-8d1d-816f20d79684
-- title:
--   Inst: cut z move End
-- statement:
--   The Inst construction uses the cut z move End property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowMove.lean#L135-L142
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowMove.lean#L135-L142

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

theorem ThreeFlow.Inst.cut_z_moveEnd (h : EdgeUV I e u v) :
    (moveEnd I.M e u I.z).cut {I.z} = insert e (I.M.cut {I.z}) := by sorry
