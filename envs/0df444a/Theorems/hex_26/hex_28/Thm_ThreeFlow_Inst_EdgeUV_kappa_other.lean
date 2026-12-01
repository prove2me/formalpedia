-- Prove2me | Theorems.hex_26.hex_28.Thm_ThreeFlow_Inst_EdgeUV_kappa_other
-- name    : ThreeFlow.Inst.EdgeUV.kappa_other
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:18:59.831337+00:00
-- url     : https://prove2.me/theorems/262870f3-d557-5c5a-8ff4-59f23355c776
-- title:
--   Edge UV: kappa other
-- statement:
--   The Edge UV construction uses the kappa other property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowMove.lean#L93-L100
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowMove.lean#L93-L100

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

theorem ThreeFlow.Inst.EdgeUV.kappa_other (h : EdgeUV I e u v) (g : E → ZMod 3) {x : V} (hxu : x ≠ u)
    (hxz : x ≠ I.z) : kappa (moveEnd I.M e u I.z) g x e = kappa I.M g x e := by sorry
