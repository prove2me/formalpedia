-- Prove2me | Theorems.hex_30.hex_9e.Thm_ThreeFlow_Inst_mem_contrW_W
-- name    : ThreeFlow.Inst.mem_contrW_W
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:11:14.4338+00:00
-- url     : https://prove2.me/theorems/309ed772-9e9e-5bd0-9197-7774572779fa
-- title:
--   Inst: mem contr W W
-- statement:
--   The Inst construction uses the mem contr W W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowContract.lean#L197-L207
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowContract.lean#L197-L207

module
public import Definitions.hex_f9.hex_c9.Def_ThreeFlowLib_ThreeFlowDelete
public import Definitions.hex_92.hex_e2.Def_ThreeFlowLib_ThreeFlowContract
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
variable {I : Inst V E} {A : Finset V} {a : V}

theorem ThreeFlow.Inst.mem_contrW_W (ha : a ∈ A) (hAW : A ⊆ I.W) {v : V} :
    v ∈ (I.contrW A a).W ↔ v = a ∨ (v ∈ I.W ∧ v ∉ A) := by sorry
