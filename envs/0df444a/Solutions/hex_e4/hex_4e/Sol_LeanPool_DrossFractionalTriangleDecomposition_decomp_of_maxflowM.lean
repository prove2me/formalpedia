-- Prove2me | solution 1 for LeanPool.DrossFractionalTriangleDecomposition.decomp_of_maxflowM
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:27:42.289494+00:00
-- url     : https://prove2.me/submissions/e2ed468f-b830-4191-bca5-401f80d16f04

module
public import Definitions.hex_be.hex_aa.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_Cancellation
public import Definitions.hex_a5.hex_e3.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_TransferBound
public import Mathlib.Tactic.Ring
public import Definitions.hex_6b.hex_62.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_Coverage
public import Theorems.hex_bd.hex_95.Thm_LeanPool_DrossFractionalTriangleDecomposition_triWeight_coverage
public import Theorems.hex_54.hex_b0.Thm_LeanPool_DrossFractionalTriangleDecomposition_triWeight_nonneg


set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace LeanPool.DrossFractionalTriangleDecomposition
theorem _root_.solution (G : SimpleGraph V) [DecidableRel G.Adj]
    (wΔ : ℝ) (hwΔ : 0 < wΔ) (hmd2 : 2 ≤ G.minDegree)
    (hbal : ∑ e ∈ G.edgeFinset, ((triThrough G e : ℝ) * wΔ - 1) = 0)
    (F : Contrib.MaxFlowMinCut.Flow (drossNet G wΔ)) (hF : F.value = demand G wΔ)
    (hNoHDT : ∀ u v w : V, G.Adj u v → G.Adj u w → G.Adj v w →
      G.minDegree + 2 ≤ G.degree u → G.minDegree + 2 ≤ G.degree v →
      G.minDegree + 2 ≤ G.degree w → False) :
    FractionalTriangleDecomp G :=
  ⟨triWeight G wΔ F, triWeight_nonneg G wΔ hwΔ hmd2 F hNoHDT,
    fun e he => triWeight_coverage G wΔ hbal F hF e he⟩
end LeanPool.DrossFractionalTriangleDecomposition
