-- Prove2me | Theorems.hex_1f.hex_ef.Thm_ThreeFlow_contrM_bd_of_mem_ne
-- name    : ThreeFlow.contrM_bd_of_mem_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:12:03.758041+00:00
-- url     : https://prove2.me/theorems/1fef443e-2628-504d-956b-9753bcc08ad1
-- title:
--   Three Flow: contr M bd of mem ne
-- statement:
--   The Three Flow construction uses the contr M bd of mem ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowContract.lean#L86-L98
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowContract.lean#L86-L98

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
variable (M : MG V E) {A : Finset V} {a : V}

theorem ThreeFlow.contrM_bd_of_mem_ne (g : E → ZMod 3) {v : V} (hv : v ∈ A) (hva : v ≠ a) :
    (contrM M A a).bd g v = 0 := by sorry
