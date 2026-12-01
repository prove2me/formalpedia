-- Prove2me | Theorems.hex_42.hex_f5.Thm_ThreeFlow_kappa_congr_val
-- name    : ThreeFlow.kappa_congr_val
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:07:22.468939+00:00
-- url     : https://prove2.me/theorems/42f5d200-09f6-5f56-b481-2a7ef6a1ea50
-- title:
--   Three Flow: kappa congr val
-- statement:
--   The Three Flow construction uses the kappa congr val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowDelete.lean#L85-L87
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowDelete.lean#L85-L87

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

theorem ThreeFlow.kappa_congr_val {M : MG V E} {g h : E → ZMod 3} {v : V} {e : E} (hgh : g e = h e) :
    kappa M g v e = kappa M h v e := by sorry
