-- Prove2me | Theorems.hex_17.hex_79.Thm_ThreeFlow_cut_delE_subset
-- name    : ThreeFlow.cut_delE_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:08:01.178103+00:00
-- url     : https://prove2.me/theorems/17790279-d489-518f-b935-99e74bcb32fe
-- title:
--   Three Flow: cut del E subset
-- statement:
--   The Three Flow construction uses the cut del E subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowDelete.lean#L184-L187
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowDelete.lean#L184-L187

module
public import Definitions.hex_5d.hex_70.Def_ThreeFlowLib_ThreeFlowCut
public import Definitions.hex_f9.hex_c9.Def_ThreeFlowLib_ThreeFlowDelete
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]

theorem ThreeFlow.cut_delE_subset (M : MG V E) (e : E) (A : Finset V) : (delE M e).cut A ⊆ M.cut A := by sorry
