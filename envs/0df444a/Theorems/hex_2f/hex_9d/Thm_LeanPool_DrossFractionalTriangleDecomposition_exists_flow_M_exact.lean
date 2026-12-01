-- Prove2me | Theorems.hex_2f.hex_9d.Thm_LeanPool_DrossFractionalTriangleDecomposition_exists_flow_M_exact
-- name    : LeanPool.DrossFractionalTriangleDecomposition.exists_flow_M_exact
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:29:17.16624+00:00
-- url     : https://prove2.me/theorems/2f9d3c62-c94b-5c9a-bb78-1fd2907b5eed
-- title:
--   Dross Fractional Triangle Decomposition: exists flow M exact
-- statement:
--   The auxiliary network has a flow whose value is exactly its demand.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/ExactFlow.lean#L43-L60
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/ExactFlow.lean#L43-L60

module
public import Definitions.hex_08.hex_03.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_ExactCutBound
public import Definitions.hex_24.hex_5e.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_ExactFlow
set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem LeanPool.DrossFractionalTriangleDecomposition.exists_flow_M_exact (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : 9 * Fintype.card V ≤ 10 * G.minDegree) (wΔ : ℝ) (hwΔ : 0 < wΔ)
    (hbal : ∑ e ∈ G.edgeFinset, ((triThrough G e : ℝ) * wΔ - 1) = 0)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 10)
    (hn20 : 20 ≤ Fintype.card V) (hmd2 : 2 ≤ G.minDegree)
    (hδ_eq : (Fintype.card V : ℝ) - G.minDegree = δ * (Fintype.card V : ℝ))
    (hmbound : 2 * (G.edgeFinset.card : ℝ)
      ≤ (1 - δ + 2 * δ ^ 2) * (Fintype.card V : ℝ) ^ 2 + 4 + (Fintype.card V : ℝ)
        - 6 * δ * (Fintype.card V : ℝ)) :
    ∃ F : Contrib.MaxFlowMinCut.Flow (drossNet G wΔ), F.value = demand G wΔ := by sorry
