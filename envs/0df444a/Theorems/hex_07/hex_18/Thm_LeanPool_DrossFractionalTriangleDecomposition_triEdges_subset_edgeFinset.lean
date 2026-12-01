-- Prove2me | Theorems.hex_07.hex_18.Thm_LeanPool_DrossFractionalTriangleDecomposition_triEdges_subset_edgeFinset
-- name    : LeanPool.DrossFractionalTriangleDecomposition.triEdges_subset_edgeFinset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:22:55.919613+00:00
-- url     : https://prove2.me/theorems/07182000-3c43-5928-96a0-fdd40e37c3a7
-- title:
--   Dross Fractional Triangle Decomposition: tri Edges subset edge Finset
-- statement:
--   Every edge of a graph triangle belongs to the graph.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Basic.lean#L40-L52
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Basic.lean#L40-L52

module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Definitions.hex_4d.hex_0a.Def_LeanPool_DrossFractionalTriangleDecomposition_Basic
set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [DecidableEq V]
variable [Fintype V]

theorem LeanPool.DrossFractionalTriangleDecomposition.triEdges_subset_edgeFinset (G : SimpleGraph V) [DecidableRel G.Adj]
    {t : Finset V} (ht : t ∈ G.cliqueFinset 3) : triEdges t ⊆ G.edgeFinset := by sorry
