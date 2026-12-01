-- Prove2me | Theorems.hex_2f.hex_9d.Thm_SixFlow_MG_path_edges
-- name    : SixFlow.MG.path_edges
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T21:59:23.665378+00:00
-- url     : https://prove2.me/theorems/2f9d59d2-f370-5cfb-8e23-041de7081eb1
-- title:
--   MG: path edges
-- statement:
--   A path in the shadow of `Q` gives a set of edges of `Q` connecting its support, whose
--   indicator has odd degree exactly at the two ends.
--
--   Source: https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowMG.lean#L340-L401
-- source:
--   https://github.com/jtraverso/three-flows/blob/2e0bc7c111b2e6d05d81ce9bd1c2dc58a4184f4c/ThreeFlowLib/SixFlowMG.lean#L340-L401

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

theorem SixFlow.MG.path_edges {Q : Finset E} (hQ : Q ⊆ M.act) {a b : V} (p : (M.shadow Q).Walk a b)
    (hp : p.IsPath) : ∃ P W, P ⊆ Q ∧ W ⊆ p.support.toFinset ∧ a ∈ W ∧ b ∈ W ∧ M.Conn P W ∧
      M.bd (ind P (1 : ZMod 2)) = fun v => (if v = a then 1 else 0) + (if v = b then 1 else 0) := by sorry
