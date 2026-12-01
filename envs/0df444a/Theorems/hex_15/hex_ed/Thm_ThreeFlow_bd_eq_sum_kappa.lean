-- Prove2me | Theorems.hex_15.hex_ed.Thm_ThreeFlow_bd_eq_sum_kappa
-- name    : ThreeFlow.bd_eq_sum_kappa
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:03:13.000267+00:00
-- url     : https://prove2.me/theorems/15edce73-7089-56cb-93e0-623a3dff013f
-- title:
--   Three Flow: bd eq sum kappa
-- statement:
--   The Three Flow construction uses the bd eq sum kappa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowCut.lean#L84-L89
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowCut.lean#L84-L89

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

theorem ThreeFlow.bd_eq_sum_kappa (M : MG V E) (g : E → ZMod 3) (v : V) (T : Finset E) (hT : M.act ⊆ T) :
    M.bd g v = ∑ e ∈ T, kappa M g v e := by sorry
