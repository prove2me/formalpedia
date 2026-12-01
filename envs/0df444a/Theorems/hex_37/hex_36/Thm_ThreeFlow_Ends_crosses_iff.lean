-- Prove2me | Theorems.hex_37.hex_36.Thm_ThreeFlow_Ends_crosses_iff
-- name    : ThreeFlow.Ends.crosses_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:22:38.775156+00:00
-- url     : https://prove2.me/theorems/3736af9c-1661-5a6d-ab22-832a3b2e00ec
-- title:
--   Ends: crosses iff
-- statement:
--   The Ends construction uses the crosses iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowLift.lean#L61-L64
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowLift.lean#L61-L64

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
variable {M : MG V E} {e : E} {a b : V}

theorem ThreeFlow.Ends.crosses_iff (h : Ends M e a b) (A : Finset V) :
    Crosses M A e ↔ (a ∈ A ∧ b ∉ A) ∨ (a ∉ A ∧ b ∈ A) := by sorry
