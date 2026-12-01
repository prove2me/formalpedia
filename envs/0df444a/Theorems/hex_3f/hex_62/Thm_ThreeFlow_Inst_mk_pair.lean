-- Prove2me | Theorems.hex_3f.hex_62.Thm_ThreeFlow_Inst_mk_pair
-- name    : ThreeFlow.Inst.mk_pair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:31:32.037396+00:00
-- url     : https://prove2.me/theorems/3f62ec60-02eb-5e8b-ac96-ad82b9f7e02e
-- title:
--   Inst: mk pair
-- statement:
--   The Inst construction uses the mk pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L523-L532
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L523-L532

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

theorem ThreeFlow.Inst.mk_pair (hI : I.Good) (hdig : I.NoDigon) {u : V} (hu : u ∈ I.W) {x y : E}
    (hx : x ∈ I.M.cut {u}) (hy : y ∈ I.M.cut {u}) (hxy : x ≠ y)
    (hR : ¬ (other I.M u x = I.z ∧ other I.M u y = I.z)) :
    ∃ p q a b, ((p = x ∧ q = y) ∨ (p = y ∧ q = x)) ∧ PairData I.M u p q a b ∧ b ∈ I.W := by sorry
