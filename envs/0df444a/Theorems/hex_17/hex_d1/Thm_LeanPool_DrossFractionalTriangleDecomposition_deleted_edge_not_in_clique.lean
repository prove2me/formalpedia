-- Prove2me | Theorems.hex_17.hex_d1.Thm_LeanPool_DrossFractionalTriangleDecomposition_deleted_edge_not_in_clique
-- name    : LeanPool.DrossFractionalTriangleDecomposition.deleted_edge_not_in_clique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:32:22.28937+00:00
-- url     : https://prove2.me/theorems/17d166f1-a4ea-534f-a320-d9de4854006f
-- title:
--   Dross Fractional Triangle Decomposition: deleted edge not in clique
-- statement:
--   The Dross Fractional Triangle Decomposition construction uses the deleted edge not in clique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/PeelingLift.lean#L55-L66
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/PeelingLift.lean#L55-L66

module
public import Definitions.hex_b3.hex_f1.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_PeelingDegree
public import Mathlib.Tactic.NormNum
public import Definitions.hex_1a.hex_ea.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_PeelingLift
set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem LeanPool.DrossFractionalTriangleDecomposition.deleted_edge_not_in_clique (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset (Sym2 V)) {e : Sym2 V} (heS : e ∈ S) {n : ℕ} {t : Finset V}
    (ht : t ∈ (G.deleteEdges S).cliqueFinset n) : e ∉ triEdges t := by sorry
