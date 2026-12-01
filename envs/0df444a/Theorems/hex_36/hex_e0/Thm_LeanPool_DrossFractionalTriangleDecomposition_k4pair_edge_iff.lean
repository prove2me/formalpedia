-- Prove2me | Theorems.hex_36.hex_e0.Thm_LeanPool_DrossFractionalTriangleDecomposition_k4pair_edge_iff
-- name    : LeanPool.DrossFractionalTriangleDecomposition.k4pair_edge_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:26:43.814712+00:00
-- url     : https://prove2.me/theorems/36e0efd7-22c4-528d-bb91-56001d3affcd
-- title:
--   Dross Fractional Triangle Decomposition: k4pair edge iff
-- statement:
--   A rooted K₄ pair is characterized by both partner endpoints being common neighbours.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/CutBridges.lean#L26-L59
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/CutBridges.lean#L26-L59

module
public import Definitions.hex_6b.hex_62.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_Coverage
public import Definitions.hex_ee.hex_eb.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_K4Counting
public import Definitions.hex_76.hex_98.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_CutBridges
set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem LeanPool.DrossFractionalTriangleDecomposition.k4pair_edge_iff (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v)
    {c d : V} (hcd : G.Adj c d) :
    K4pair G (s(u, v)) (s(c, d)) ↔
      (c ∈ G.neighborFinset u ∩ G.neighborFinset v ∧
        d ∈ G.neighborFinset u ∩ G.neighborFinset v) := by sorry
