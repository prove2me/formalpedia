-- Prove2me | Theorems.hex_0a.hex_44.Thm_ThreeFlow_Inst_bs_inter_union
-- name    : ThreeFlow.Inst.bs_inter_union
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:42:43.222019+00:00
-- url     : https://prove2.me/theorems/0a4469de-b8f4-57a8-857a-12a0222b08c1
-- title:
--   Inst: bs inter union
-- statement:
--   The Inst construction uses the bs inter union property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFive.lean#L100-L103
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFive.lean#L100-L103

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
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
variable {I : Inst V E}

theorem ThreeFlow.Inst.bs_inter_union (I : Inst V E) (A B : Finset V) :
    I.bs (A ∩ B) + I.bs (A ∪ B) = I.bs A + I.bs B := by sorry
