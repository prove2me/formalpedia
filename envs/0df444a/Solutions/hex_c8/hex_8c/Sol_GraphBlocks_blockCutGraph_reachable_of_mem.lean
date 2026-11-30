-- Prove2me | solution 1 for GraphBlocks.blockCutGraph_reachable_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:34:25.15197+00:00
-- url     : https://prove2.me/submissions/324ca507-1ac6-431d-8bb1-b84ff8d5a6e3

module
public import Mathlib
public import Definitions.hex_1c.hex_4d.Def_ChoosabilityLib_ErdosRubinTaylor
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
public import Theorems.hex_ca.hex_e1.Thm_GraphBlocks_isCutVertex_iff
public import Theorems.hex_89.hex_75.Thm_GraphBlocks_blockCutGraph_adj_inl_inr

set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open GraphBlocks
variable {V : Type*} (G : SimpleGraph V)
open ErdosRubinTaylor
namespace GraphBlocks
theorem _root_.solution [Finite V] (B B' : {B : Set V // IsBlock G B}) {x : V}
    (hx : x ∈ B.1) (hx' : x ∈ B'.1) :
    (blockCutGraph G).Reachable (Sum.inl B) (Sum.inl B') := by
  by_cases h : B = B'
  · rw [h]
  · have hc : IsCutVertex G x :=
      (isCutVertex_iff G x).2 ⟨B.1, B'.1, B.2, B'.2, fun e => h (Subtype.ext e), hx, hx'⟩
    exact ((blockCutGraph_adj_inl_inr G B ⟨x, hc⟩).2 hx).reachable.trans
      ((blockCutGraph_adj_inl_inr G B' ⟨x, hc⟩).2 hx').symm.reachable
end GraphBlocks
