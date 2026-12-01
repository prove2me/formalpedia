-- Prove2me | Theorems.hex_35.hex_74.Thm_ThreeFlow_bd_congr_at
-- name    : ThreeFlow.bd_congr_at
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:08:01.774221+00:00
-- url     : https://prove2.me/theorems/3574ec44-51ed-4670-95f9-eb99055b3e8b
-- title:
--   Three Flow: bd congr at
-- statement:
--   The net inflow at `v` only depends on the values at the edges crossing `{v}`.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowDelete.lean#L90-L97
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowDelete.lean#L90-L97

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

theorem ThreeFlow.bd_congr_at (M : MG V E) {f g : E → ZMod 3} {v : V}
    (h : ∀ e ∈ M.cut {v}, f e = g e) : M.bd f v = M.bd g v := by sorry
