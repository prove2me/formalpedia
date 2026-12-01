-- Prove2me | Theorems.hex_09.hex_8b.Thm_ThreeFlow_bd_moveEnd
-- name    : ThreeFlow.bd_moveEnd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T22:18:55.990268+00:00
-- url     : https://prove2.me/theorems/098b0728-c395-527b-8a58-f7c411e4339f
-- title:
--   Three Flow: bd move End
-- statement:
--   The Three Flow construction uses the bd move End property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowMove.lean#L46-L49
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/ThreeFlowMove.lean#L46-L49

module
public import Definitions.hex_81.hex_90.Def_ThreeFlowLib_ThreeFlowTight
public import Definitions.hex_a5.hex_5c.Def_ThreeFlowLib_ThreeFlowMove
set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]

theorem ThreeFlow.bd_moveEnd (M : MG V E) (e : E) (u w : V) (g : E → ZMod 3) (v : V) :
    (moveEnd M e u w).bd g v + kappa M g v e = M.bd g v + kappa (moveEnd M e u w) g v e := by sorry
