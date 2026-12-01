-- Prove2me | Theorems.hex_30.hex_b3.Thm_ThreeFlow_liftVal_of_ne
-- name    : ThreeFlow.liftVal_of_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:23:06.419637+00:00
-- url     : https://prove2.me/theorems/30b35a07-c2a4-5378-8965-dbb5645f6eb3
-- title:
--   Three Flow: lift Val of ne
-- statement:
--   The Three Flow construction uses the lift Val of ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowLift.lean#L202-L203
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowLift.lean#L202-L203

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

theorem ThreeFlow.liftVal_of_ne {f' : E → ZMod 3} {e : E} (he : e ≠ q) : liftVal M u p q b f' e = f' e := by sorry
