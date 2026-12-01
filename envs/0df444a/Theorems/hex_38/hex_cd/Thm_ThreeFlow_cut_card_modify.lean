-- Prove2me | Theorems.hex_38.hex_cd.Thm_ThreeFlow_cut_card_modify
-- name    : ThreeFlow.cut_card_modify
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:03:29.057135+00:00
-- url     : https://prove2.me/theorems/38cdf099-1d79-5460-b7da-1bcd4dbced32
-- title:
--   Three Flow: cut card modify
-- statement:
--   Cut sizes of two multigraphs agreeing outside `F`.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowCut.lean#L79-L82
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowCut.lean#L79-L82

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

theorem ThreeFlow.cut_card_modify {M M' : MG V E} {F : Finset E} (h : AgreeOff M M' F) (A : Finset V) :
    (M'.cut A).card + ∑ e ∈ F, chi M A e = (M.cut A).card + ∑ e ∈ F, chi M' A e := by sorry
