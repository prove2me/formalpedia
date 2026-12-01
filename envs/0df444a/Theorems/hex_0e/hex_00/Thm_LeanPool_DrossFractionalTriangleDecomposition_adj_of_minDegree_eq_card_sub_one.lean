-- Prove2me | Theorems.hex_0e.hex_00.Thm_LeanPool_DrossFractionalTriangleDecomposition_adj_of_minDegree_eq_card_sub_one
-- name    : LeanPool.DrossFractionalTriangleDecomposition.adj_of_minDegree_eq_card_sub_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:30:04.649123+00:00
-- url     : https://prove2.me/theorems/0e007fcf-315f-566e-b158-6370b2b432c3
-- title:
--   Dross Fractional Triangle Decomposition: adj of min Degree eq card sub one
-- statement:
--   Maximum minimum degree forces all distinct vertices to be adjacent.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/CompleteCase.lean#L42-L64
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/CompleteCase.lean#L42-L64

module
public import Definitions.hex_2d.hex_71.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_DenseBase
public import Definitions.hex_e8.hex_17.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_CompleteCase
set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V]

theorem LeanPool.DrossFractionalTriangleDecomposition.adj_of_minDegree_eq_card_sub_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : G.minDegree = Fintype.card V - 1) {u v : V} (huv : u ≠ v) :
    G.Adj u v := by sorry
