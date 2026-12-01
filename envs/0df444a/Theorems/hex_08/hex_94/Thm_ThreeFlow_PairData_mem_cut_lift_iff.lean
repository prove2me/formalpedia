-- Prove2me | Theorems.hex_08.hex_94.Thm_ThreeFlow_PairData_mem_cut_lift_iff
-- name    : ThreeFlow.PairData.mem_cut_lift_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:29:33.733766+00:00
-- url     : https://prove2.me/theorems/0894497a-c9cb-5bd6-bdd1-f02435e5f2d8
-- title:
--   Pair Data: mem cut lift iff
-- statement:
--   The Pair Data construction uses the mem cut lift iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L82-L94
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L82-L94

module
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
public import Definitions.hex_7f.hex_ea.Def_ThreeFlowLib_ThreeFlowForty
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
variable {M : MG V E} {u a b x y : V} {p q e : E}

theorem ThreeFlow.PairData.mem_cut_lift_iff (h : PairData M u p q a b) {A : Finset V} (huA : u ∉ A)
    (hbA : b ∉ A) : e ∈ (liftPair M u p q b).cut A ↔ e ∈ M.cut A ∧ e ≠ q := by sorry
