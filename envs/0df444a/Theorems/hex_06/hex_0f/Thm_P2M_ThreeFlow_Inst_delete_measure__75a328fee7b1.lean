-- Prove2me | Theorems.hex_06.hex_0f.Thm_P2M_ThreeFlow_Inst_delete_measure__75a328fee7b1
-- name    : P2M_ThreeFlow_Inst_delete_measure__75a328fee7b1
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:33:48.936951+00:00
-- url     : https://prove2.me/theorems/060f3522-6d99-5436-b4bf-219ec4a436ba
-- title:
--   P2 M Three Flow Inst delete measure  75a328fee7b1: P2 M Three Flow Inst delete measure  75a328fee7b1
-- statement:
--   The P2 M Three Flow Inst delete measure  75a328fee7b1 construction uses the P2 M Three Flow Inst delete measure  75a328fee7b1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFlip.lean#L124-L131
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFlip.lean#L124-L131

module
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
public import Definitions.hex_f4.hex_ed.Def_ThreeFlowLib_ThreeFlowFlip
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

theorem P2M_ThreeFlow_Inst_delete_measure__75a328fee7b1 {e : E} (he : e ∈ I.M.act) (s : ZMod 3) :
    (I.delete e s).measure < I.measure := by sorry

alias «ThreeFlow».«Inst».«delete_measure'» := P2M_ThreeFlow_Inst_delete_measure__75a328fee7b1
