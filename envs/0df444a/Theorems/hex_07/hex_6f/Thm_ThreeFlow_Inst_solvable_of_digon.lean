-- Prove2me | Theorems.hex_07.hex_6f.Thm_ThreeFlow_Inst_solvable_of_digon
-- name    : ThreeFlow.Inst.solvable_of_digon
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:13:51.261162+00:00
-- url     : https://prove2.me/theorems/076f1b5e-3a7d-577c-9ccc-54478de0ebbd
-- title:
--   Inst: solvable of digon
-- statement:
--   **Reduction: contracting a digon.**
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowSplit.lean#L70-L158
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowSplit.lean#L70-L158

module
public import Definitions.hex_92.hex_e2.Def_ThreeFlowLib_ThreeFlowContract
public import Definitions.hex_41.hex_1e.Def_ThreeFlowLib_ThreeFlowSplit
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst

theorem ThreeFlow.Inst.solvable_of_digon {I : Inst V E} (ih : I.IH) (hI : I.Good) {u v : V} (huv : u ≠ v)
    (hu : u ∈ I.W) (hv : v ∈ I.W) {e1 e2 : E} (h12 : e1 ≠ e2) (he1 : e1 ∈ I.M.act)
    (he2 : e2 ∈ I.M.act)
    (hends1 : (I.M.src e1 = u ∧ I.M.tgt e1 = v) ∨ (I.M.src e1 = v ∧ I.M.tgt e1 = u))
    (hends2 : (I.M.src e2 = u ∧ I.M.tgt e2 = v) ∨ (I.M.src e2 = v ∧ I.M.tgt e2 = u)) :
    I.Solvable := by sorry
