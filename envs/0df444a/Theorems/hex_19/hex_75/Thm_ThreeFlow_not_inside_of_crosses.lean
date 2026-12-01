-- Prove2me | Theorems.hex_19.hex_75.Thm_ThreeFlow_not_inside_of_crosses
-- name    : ThreeFlow.not_inside_of_crosses
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:13:47.005781+00:00
-- url     : https://prove2.me/theorems/1975b25a-019f-5a70-8f50-79895f0f00a9
-- title:
--   Three Flow: not inside of crosses
-- statement:
--   The Three Flow construction uses the not inside of crosses property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowSplit.lean#L48-L57
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowSplit.lean#L48-L57

module
public import Definitions.hex_92.hex_e2.Def_ThreeFlowLib_ThreeFlowContract
public import Definitions.hex_41.hex_1e.Def_ThreeFlowLib_ThreeFlowSplit
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]

theorem ThreeFlow.not_inside_of_crosses {M : MG V E} {A B : Finset V} {e : E} (h : Crosses M B e)
    (hBA : ∀ v ∈ B, v ∉ A ∨ ∀ w, w ∉ B → w ∉ A) : ¬ Inside M A e := by sorry
