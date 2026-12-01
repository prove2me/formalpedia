-- Prove2me | Theorems.hex_12.hex_a3.Thm_ThreeFlow_cut_sdiff_eq_of_agreeOff
-- name    : ThreeFlow.cut_sdiff_eq_of_agreeOff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:03:12.803487+00:00
-- url     : https://prove2.me/theorems/12a31d2b-b224-5218-b642-d86f83b5ef2e
-- title:
--   Three Flow: cut sdiff eq of agree Off
-- statement:
--   The Three Flow construction uses the cut sdiff eq of agree Off property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowCut.lean#L64-L76
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowCut.lean#L64-L76

module
public import Definitions.hex_cb.hex_e2.Def_ThreeFlowLib_ThreeFlowInst
public import Definitions.hex_5d.hex_70.Def_ThreeFlowLib_ThreeFlowCut
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]

theorem ThreeFlow.cut_sdiff_eq_of_agreeOff {M M' : MG V E} {F : Finset E} (h : AgreeOff M M' F)
    (A : Finset V) : (M.cut A) \ F = (M'.cut A) \ F := by sorry
