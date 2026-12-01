-- Prove2me | Theorems.hex_23.hex_dd.Thm_ThreeFlow_Ends_of_lift
-- name    : ThreeFlow.Ends.of_lift
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:29:35.355196+00:00
-- url     : https://prove2.me/theorems/23dd904b-a0f0-566a-815a-abe3bb016bd4
-- title:
--   Ends: of lift
-- statement:
--   The Ends construction uses the of lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L74-L78
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowForty.lean#L74-L78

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

theorem ThreeFlow.Ends.of_lift (h : Ends (liftPair M u p q b) e x y) (hp : e ≠ p) : Ends M e x y := by sorry
