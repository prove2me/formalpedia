-- Prove2me | Theorems.hex_37.hex_ff.Thm_ThreeFlow_PairData_chi_lift
-- name    : ThreeFlow.PairData.chi_lift
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:22:50.737599+00:00
-- url     : https://prove2.me/theorems/37ff597e-8c0a-5267-98b4-c4bd6123cdba
-- title:
--   Pair Data: chi lift
-- statement:
--   The Pair Data construction uses the chi lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowLift.lean#L133-L138
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowLift.lean#L133-L138

module
public import Definitions.hex_a5.hex_5c.Def_ThreeFlowLib_ThreeFlowMove
public import Definitions.hex_69.hex_a0.Def_ThreeFlowLib_ThreeFlowLift
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
variable {M : MG V E} {u a b : V} {p q : E}

theorem ThreeFlow.PairData.chi_lift (h : PairData M u p q a b) (A : Finset V) :
    chi (liftPair M u p q b) A p + chi (liftPair M u p q b) A q =
      if (a ∈ A ∧ b ∉ A) ∨ (a ∉ A ∧ b ∈ A) then 1 else 0 := by sorry
