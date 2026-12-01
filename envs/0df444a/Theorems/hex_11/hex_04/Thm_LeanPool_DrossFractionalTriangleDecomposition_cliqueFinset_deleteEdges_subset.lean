-- Prove2me | Theorems.hex_11.hex_04.Thm_LeanPool_DrossFractionalTriangleDecomposition_cliqueFinset_deleteEdges_subset
-- name    : LeanPool.DrossFractionalTriangleDecomposition.cliqueFinset_deleteEdges_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:32:22.295152+00:00
-- url     : https://prove2.me/theorems/1104d03b-1a82-5eda-85f1-9e56504e0ac7
-- title:
--   Dross Fractional Triangle Decomposition: clique Finset delete Edges subset
-- statement:
--   The Dross Fractional Triangle Decomposition construction uses the clique Finset delete Edges subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/PeelingLift.lean#L36-L41
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/PeelingLift.lean#L36-L41

module
public import Definitions.hex_b3.hex_f1.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_PeelingDegree
public import Mathlib.Tactic.NormNum
public import Definitions.hex_1a.hex_ea.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_PeelingLift
set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem LeanPool.DrossFractionalTriangleDecomposition.cliqueFinset_deleteEdges_subset (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset (Sym2 V)) (n : ℕ) :
    (G.deleteEdges S).cliqueFinset n ⊆ G.cliqueFinset n := by sorry
