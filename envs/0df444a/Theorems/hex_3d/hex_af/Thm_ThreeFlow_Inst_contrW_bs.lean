-- Prove2me | Theorems.hex_3d.hex_af.Thm_ThreeFlow_Inst_contrW_bs
-- name    : ThreeFlow.Inst.contrW_bs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:11:48.470591+00:00
-- url     : https://prove2.me/theorems/3dafa01d-9b33-5b36-bcf5-1947c1fe4a2a
-- title:
--   Inst: contr W bs
-- statement:
--   The Inst construction uses the contr W bs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowContract.lean#L253-L280
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowContract.lean#L253-L280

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

theorem ThreeFlow.Inst.contrW_bs (ha : a ∈ A) (hAW : A ⊆ I.W) {B : Finset V} (hB : B ⊆ (I.contrW A a).W) :
    (I.contrW A a).bs B = I.bs (expand A a B) := by sorry
