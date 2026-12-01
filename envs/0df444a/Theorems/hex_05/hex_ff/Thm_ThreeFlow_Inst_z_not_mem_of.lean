-- Prove2me | Theorems.hex_05.hex_ff.Thm_ThreeFlow_Inst_z_not_mem_of
-- name    : ThreeFlow.Inst.z_not_mem_of
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:11:32.340153+00:00
-- url     : https://prove2.me/theorems/05ffb87f-d675-5c37-8155-93d4aaec8e40
-- title:
--   Inst: z not mem of
-- statement:
--   The Inst construction uses the z not mem of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowContract.lean#L287-L287
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowContract.lean#L287-L287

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

theorem ThreeFlow.Inst.z_not_mem_of (hAW : A ⊆ I.W) : I.z ∉ A := by sorry
