-- Prove2me | solution 1 for LeanPool.DrossFractionalTriangleDecomposition.k4pair_count_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:27:12.490329+00:00
-- url     : https://prove2.me/submissions/58c2b96f-941e-467e-ae1d-430b8f4bc5cb

module
public import Definitions.hex_6b.hex_62.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_Coverage
public import Definitions.hex_ee.hex_eb.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_K4Counting
public import Definitions.hex_76.hex_98.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_CutBridges
public import Theorems.hex_36.hex_e0.Thm_LeanPool_DrossFractionalTriangleDecomposition_k4pair_edge_iff
public import Theorems.hex_39.hex_4d.Thm_Contrib_MaxFlowMinCut_mem_reachableSet
attribute [local simp] Contrib.MaxFlowMinCut.mem_reachableSet



set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace LeanPool.DrossFractionalTriangleDecomposition
theorem _root_.solution (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (huv : G.Adj u v) :
    (G.edgeFinset.filter (fun e' => K4pair G (s(u, v)) e')).card = numK4Through G u v := by
  rw [numK4Through]
  congr 1
  apply Finset.filter_congr
  intro e' he'
  rw [SimpleGraph.mem_edgeFinset] at he'
  induction e' using Sym2.inductionOn with
  | hf c d =>
    rw [SimpleGraph.mem_edgeSet] at he'
    rw [k4pair_edge_iff G huv he']
    simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq]
end LeanPool.DrossFractionalTriangleDecomposition
