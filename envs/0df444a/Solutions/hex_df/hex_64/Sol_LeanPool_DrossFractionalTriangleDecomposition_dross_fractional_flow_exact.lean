-- Prove2me | solution 1 for LeanPool.DrossFractionalTriangleDecomposition.dross_fractional_flow_exact
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:34:12.142942+00:00
-- url     : https://prove2.me/submissions/7f6d1bb9-ecaf-425a-ad00-3ee74896c2f1

module
public import Definitions.hex_1a.hex_ea.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_PeelingLift
public import Definitions.hex_cd.hex_40.Def_LeanPool_DrossFractionalTriangleDecomposition_Main
public import Theorems.hex_39.hex_4d.Thm_Contrib_MaxFlowMinCut_mem_reachableSet
public import Theorems.hex_b1.hex_94.Thm_LeanPool_DrossFractionalTriangleDecomposition_dross_fractional_flow_noHDT_exact
public import Theorems.hex_3b.hex_a7.Thm_LeanPool_DrossFractionalTriangleDecomposition_lift_fractional_decomp_triangle
public import Theorems.hex_95.hex_3e.Thm_LeanPool_DrossFractionalTriangleDecomposition_peeled_heavy_triangle_fewer_edges
public import Theorems.hex_35.hex_95.Thm_LeanPool_DrossFractionalTriangleDecomposition_peeled_heavy_triangle_minDegree
attribute [local simp] Contrib.MaxFlowMinCut.mem_reachableSet



set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace LeanPool.DrossFractionalTriangleDecomposition
theorem _root_.solution (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : 9 * Fintype.card V ≤ 10 * G.minDegree) :
    FractionalTriangleDecomp G := by
  classical
  induction m : G.edgeFinset.card using Nat.strong_induction_on generalizing G with
  | h m ih =>
    by_cases hNoHDT : ∀ u v w : V, G.Adj u v → G.Adj u w → G.Adj v w →
        G.minDegree + 2 ≤ G.degree u → G.minDegree + 2 ≤ G.degree v →
        G.minDegree + 2 ≤ G.degree w → False
    · exact dross_fractional_flow_noHDT_exact G h hNoHDT
    · push Not at hNoHDT
      obtain ⟨u, v, w, huv, huw, hvw, hu, hv, hw, _⟩ := hNoHDT
      let G' := G.deleteEdges (triEdges {u, v, w})
      have hmin : G'.minDegree = G.minDegree :=
        peeled_heavy_triangle_minDegree G hu hv hw
      have hlt : G'.edgeFinset.card < G.edgeFinset.card :=
        peeled_heavy_triangle_fewer_edges G huv huw hvw
      have hdec : FractionalTriangleDecomp G' := by
        apply ih G'.edgeFinset.card (by omega) G'
        · simpa [hmin] using h
        · rfl
      exact lift_fractional_decomp_triangle G huv huw hvw hdec
end LeanPool.DrossFractionalTriangleDecomposition
