-- Prove2me | Theorems.hex_13.hex_6e.Thm_ThreeFlow_bd_eq_sum_cut
-- name    : ThreeFlow.bd_eq_sum_cut
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:35:29.824137+00:00
-- url     : https://prove2.me/theorems/136ee421-13e2-5db0-bf49-7984d9aabba8
-- title:
--   Three Flow: bd eq sum cut
-- statement:
--   The Three Flow construction uses the bd eq sum cut property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowAbsorb.lean#L43-L48
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowAbsorb.lean#L43-L48

module
public import Definitions.hex_f4.hex_ed.Def_ThreeFlowLib_ThreeFlowFlip
public import Definitions.hex_7c.hex_47.Def_ThreeFlowLib_ThreeFlowAbsorb
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]

theorem ThreeFlow.bd_eq_sum_cut (M : MG V E) (g : E → ZMod 3) (v : V) :
    M.bd g v = ∑ e ∈ M.cut {v}, kappa M g v e := by sorry
