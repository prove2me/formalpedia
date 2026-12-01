-- Prove2me | Theorems.hex_07.hex_be.Thm_SixFlow_MG_reachable_of_mem
-- name    : SixFlow.MG.reachable_of_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T21:57:37.113053+00:00
-- url     : https://prove2.me/theorems/07be222d-5f35-5306-bfea-a6409a7e767d
-- title:
--   MG: reachable of mem
-- statement:
--   An edge of `Q` makes its ends adjacent or equal in the shadow of `Q`.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowMG.lean#L231-L235
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowMG.lean#L231-L235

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

theorem SixFlow.MG.reachable_of_mem {Q : Finset E} {e : E} (he : e ∈ Q) :
    (M.shadow Q).Reachable (M.src e) (M.tgt e) := by sorry
