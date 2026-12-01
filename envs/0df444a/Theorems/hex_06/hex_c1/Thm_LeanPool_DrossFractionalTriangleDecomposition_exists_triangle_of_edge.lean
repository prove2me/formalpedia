-- Prove2me | Theorems.hex_06.hex_c1.Thm_LeanPool_DrossFractionalTriangleDecomposition_exists_triangle_of_edge
-- name    : LeanPool.DrossFractionalTriangleDecomposition.exists_triangle_of_edge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:29:32.184157+00:00
-- url     : https://prove2.me/theorems/06c1df13-2682-5347-b20f-6b4461cb7330
-- title:
--   Dross Fractional Triangle Decomposition: exists triangle of edge
-- statement:
--   Under the nine-tenths minimum-degree hypothesis, every nonempty graph
--   contains a triangle.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/DenseBase.lean#L40-L64
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/DenseBase.lean#L40-L64

module
public import Definitions.hex_24.hex_5e.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_ExactFlow
public import Mathlib.Tactic.Positivity
public import Definitions.hex_2d.hex_71.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_DenseBase
set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem LeanPool.DrossFractionalTriangleDecomposition.exists_triangle_of_edge (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : 9 * Fintype.card V ≤ 10 * G.minDegree) (hm : G.edgeFinset.Nonempty) :
    0 < (G.cliqueFinset 3).card := by sorry
