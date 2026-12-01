-- Prove2me | Theorems.hex_01.hex_88.Thm_ThreeFlow_kappa_of_not_crosses
-- name    : ThreeFlow.kappa_of_not_crosses
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:07:23.910891+00:00
-- url     : https://prove2.me/theorems/0188c733-a5e3-5279-851c-d726e3cf8c40
-- title:
--   Three Flow: kappa of not crosses
-- statement:
--   The Three Flow construction uses the kappa of not crosses property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowDelete.lean#L59-L62
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowDelete.lean#L59-L62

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

theorem ThreeFlow.kappa_of_not_crosses {M : MG V E} {v : V} {e : E} (h : ¬ Crosses M {v} e)
    (g : E → ZMod 3) : kappa M g v e = 0 := by sorry
