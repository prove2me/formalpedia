-- Prove2me | Theorems.hex_41.hex_95.Thm_LeanPool_DrossFractionalTriangleDecomposition_k4_lower_bound
-- name    : LeanPool.DrossFractionalTriangleDecomposition.k4_lower_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:23:59.857104+00:00
-- url     : https://prove2.me/theorems/4195c9d1-0e71-5ca3-a18a-44ee63651cd6
-- title:
--   Dross Fractional Triangle Decomposition: k4 lower bound
-- statement:
--   **A6 — K₄ counting lower bound.** If every vertex fails to be adjacent to at most `d`
--   other vertices (the complement of the min-degree hypothesis `δ(G) ≥ |V| − d`), then the
--   edge `uv` lies in at least `T_e·(T_e − d)/2` copies of `K₄`.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/K4Counting.lean#L159-L165
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/K4Counting.lean#L159-L165

module
public import Definitions.hex_4d.hex_0a.Def_LeanPool_DrossFractionalTriangleDecomposition_Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card
public import Definitions.hex_ee.hex_eb.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_K4Counting
set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem LeanPool.DrossFractionalTriangleDecomposition.k4_lower_bound (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (d : ℕ) (hd : ∀ w, Fintype.card V - G.degree w ≤ d) :
    codeg G u v * (codeg G u v - d) ≤ 2 * numK4Through G u v := by sorry
