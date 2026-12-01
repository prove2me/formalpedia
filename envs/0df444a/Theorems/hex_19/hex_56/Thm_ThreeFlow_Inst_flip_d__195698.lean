-- Prove2me | Theorems.hex_19.hex_56.Thm_ThreeFlow_Inst_flip_d__195698
-- name    : ThreeFlow.Inst.flip_d
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:35:58.145528+00:00
-- url     : https://prove2.me/theorems/195698d3-55a8-5c25-9804-82e2e50dcaba
-- title:
--   Inst: flip d
-- statement:
--   The Inst construction uses the flip d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFlip.lean#L77-L77
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowFlip.lean#L77-L77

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

theorem ThreeFlow.Inst.flip_d (e : E) (A : Finset V) : (I.flip e).d A = I.d A := by sorry
