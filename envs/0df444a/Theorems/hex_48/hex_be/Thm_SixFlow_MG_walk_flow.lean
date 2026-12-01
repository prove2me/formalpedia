-- Prove2me | Theorems.hex_48.hex_be.Thm_SixFlow_MG_walk_flow
-- name    : SixFlow.MG.walk_flow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T21:57:51.77216+00:00
-- url     : https://prove2.me/theorems/48be42c4-5dde-5986-841a-6a68721a3f06
-- title:
--   MG: walk flow
-- statement:
--   A walk in the shadow of `Q` carries an integer function supported on `Q` sending one unit
--   from its start to its end.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowMG.lean#L276-L298
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowMG.lean#L276-L298

module
public import Mathlib
public import Definitions.hex_86.hex_00.Def_ThreeFlowLib_SixFlowMG
set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
attribute [local instance low] Classical.propDecidable
open SixFlow
open SixFlow.MG
variable {V E : Type*} [Fintype V] {A : Type*} [AddCommGroup A] (M : MG V E)
variable {M}

theorem SixFlow.MG.walk_flow {Q : Finset E} (hQ : Q ⊆ M.act) {a b : V} (p : (M.shadow Q).Walk a b) :
    ∃ h : E → ℤ, (∀ e, e ∉ Q → h e = 0) ∧
      ∀ v, M.bd h v = (if v = b then 1 else 0) - (if v = a then 1 else 0) := by sorry
