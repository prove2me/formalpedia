-- Prove2me | Theorems.hex_35.hex_95.Thm_LeanPool_DrossFractionalTriangleDecomposition_peeled_heavy_triangle_minDegree
-- name    : LeanPool.DrossFractionalTriangleDecomposition.peeled_heavy_triangle_minDegree
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:32:07.273689+00:00
-- url     : https://prove2.me/theorems/35951c84-b882-53c6-9fa1-c976d6a018ec
-- title:
--   Dross Fractional Triangle Decomposition: peeled heavy triangle min Degree
-- statement:
--   The Dross Fractional Triangle Decomposition construction uses the peeled heavy triangle min Degree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/PeelingDegree.lean#L77-L118
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/PeelingDegree.lean#L77-L118

module
public import Definitions.hex_23.hex_c4.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_PeelingGeometry
public import Definitions.hex_b3.hex_f1.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_PeelingDegree
set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem LeanPool.DrossFractionalTriangleDecomposition.peeled_heavy_triangle_minDegree (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w : V} (hu : G.minDegree + 2 ≤ G.degree u)
    (hv : G.minDegree + 2 ≤ G.degree v)
    (hw : G.minDegree + 2 ≤ G.degree w) :
    (G.deleteEdges (triEdges {u, v, w})).minDegree = G.minDegree := by sorry
