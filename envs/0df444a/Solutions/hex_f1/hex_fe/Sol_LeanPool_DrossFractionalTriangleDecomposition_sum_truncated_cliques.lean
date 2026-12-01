-- Prove2me | solution 1 for LeanPool.DrossFractionalTriangleDecomposition.sum_truncated_cliques
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:33:03.29462+00:00
-- url     : https://prove2.me/submissions/25ced348-8d48-446f-87f6-32f6d744d17e

module
public import Definitions.hex_b3.hex_f1.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_PeelingDegree
public import Mathlib.Tactic.NormNum
public import Definitions.hex_1a.hex_ea.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_PeelingLift
public import Theorems.hex_11.hex_04.Thm_LeanPool_DrossFractionalTriangleDecomposition_cliqueFinset_deleteEdges_subset
public import Theorems.hex_39.hex_4d.Thm_Contrib_MaxFlowMinCut_mem_reachableSet
attribute [local simp] Contrib.MaxFlowMinCut.mem_reachableSet



set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace LeanPool.DrossFractionalTriangleDecomposition
theorem _root_.solution (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset (Sym2 V)) (n : ℕ) (a : Finset V → ℝ) (e : Sym2 V) :
    (∑ t ∈ G.cliqueFinset n,
      if e ∈ triEdges t then (if t ∈ (G.deleteEdges S).cliqueFinset n then a t else 0) else 0) =
    ∑ t ∈ (G.deleteEdges S).cliqueFinset n, if e ∈ triEdges t then a t else 0 := by
  rw [← sum_subset (cliqueFinset_deleteEdges_subset G S n)]
  · apply sum_congr rfl
    intro t ht
    simp [ht]
  · intro t htG htG'
    simp [htG']
end LeanPool.DrossFractionalTriangleDecomposition
