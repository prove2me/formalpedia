-- Prove2me | Theorems.hex_29.hex_36.Thm_ThreeFlow_Inst_not_mem_of_sub_erase
-- name    : ThreeFlow.Inst.not_mem_of_sub_erase
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:42:43.371031+00:00
-- url     : https://prove2.me/theorems/2936bee9-1ad9-538d-b604-09ac67587b5e
-- title:
--   Inst: not mem of sub erase
-- statement:
--   The Inst construction uses the not mem of sub erase property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFive.lean#L108-L109
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFive.lean#L108-L109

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

theorem ThreeFlow.Inst.not_mem_of_sub_erase {x : V} {Y : Finset V} (h : Y ⊆ I.W.erase x) : x ∉ Y := by sorry
