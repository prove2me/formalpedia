-- Prove2me | Theorems.hex_29.hex_5f.Thm_ThreeFlow_Inst_card_filter_eq_le_one
-- name    : ThreeFlow.Inst.card_filter_eq_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:38:57.254142+00:00
-- url     : https://prove2.me/theorems/295fecd3-0baf-5b86-b571-e2ae9490aa60
-- title:
--   Inst: card filter eq le one
-- statement:
--   At most one edge from `x` to a non-root vertex `y`.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowSix.lean#L70-L80
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowSix.lean#L70-L80

module
public import Definitions.hex_a3.hex_b7.Def_ThreeFlowLib_ThreeFlowCount
public import Definitions.hex_54.hex_1a.Def_ThreeFlowLib_ThreeFlowSix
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

theorem ThreeFlow.Inst.card_filter_eq_le_one (hdig : I.NoDigon) {x y : V} (hx : x ∈ I.W) (hy : y ∈ I.W)
    (hxy : x ≠ y) : ((I.M.cut {x}).filter fun e => other I.M x e = y).card ≤ 1 := by sorry
