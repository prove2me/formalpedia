-- Prove2me | Theorems.hex_14.hex_5e.Thm_ThreeFlow_Inst_pairData_of
-- name    : ThreeFlow.Inst.pairData_of
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:31:31.406183+00:00
-- url     : https://prove2.me/theorems/145ed81d-c462-51e1-b3ef-8add7f14be9b
-- title:
--   Inst: pair Data of
-- statement:
--   The Inst construction uses the pair Data of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L513-L521
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L513-L521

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
open ThreeFlow.Inst
variable {I : Inst V E}

theorem ThreeFlow.Inst.pairData_of (hI : I.Good) (hdig : I.NoDigon) {u : V} (hu : u ∈ I.W) {p q : E}
    (hp : p ∈ I.M.cut {u}) (hq : q ∈ I.M.cut {u}) (hpq : p ≠ q) (hbz : other I.M u q ≠ I.z) :
    PairData I.M u p q (other I.M u p) (other I.M u q) ∧ other I.M u q ∈ I.W := by sorry
