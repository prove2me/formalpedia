-- Prove2me | Theorems.hex_02.hex_84.Thm_ThreeFlow_cut_sdiff_le
-- name    : ThreeFlow.cut_sdiff_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:36:50.491838+00:00
-- url     : https://prove2.me/theorems/0284162a-3956-5945-8069-cc7e0ee5964d
-- title:
--   Three Flow: cut sdiff le
-- statement:
--   The Three Flow construction uses the cut sdiff le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowCount.lean#L64-L73
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowCount.lean#L64-L73

module
public import Definitions.hex_7c.hex_47.Def_ThreeFlowLib_ThreeFlowAbsorb
public import Definitions.hex_a3.hex_b7.Def_ThreeFlowLib_ThreeFlowCount
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]

theorem ThreeFlow.cut_sdiff_le (M : MG V E) {C W : Finset V} (hC : C ⊆ W) :
    (M.cut (W \ C)).card ≤ (M.cut C).card + (M.cut W).card := by sorry
