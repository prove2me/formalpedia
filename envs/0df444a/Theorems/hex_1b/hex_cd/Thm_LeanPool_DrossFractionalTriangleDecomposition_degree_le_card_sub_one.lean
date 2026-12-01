-- Prove2me | Theorems.hex_1b.hex_cd.Thm_LeanPool_DrossFractionalTriangleDecomposition_degree_le_card_sub_one
-- name    : LeanPool.DrossFractionalTriangleDecomposition.degree_le_card_sub_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:30:08.513826+00:00
-- url     : https://prove2.me/theorems/1bcdfac6-7345-5e35-9244-25bf4ed7a488
-- title:
--   Dross Fractional Triangle Decomposition: degree le card sub one
-- statement:
--   Every vertex degree is at most one less than the order of the graph.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/CompleteCase.lean#L25-L39
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/CompleteCase.lean#L25-L39

module
public import Definitions.hex_2d.hex_71.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_DenseBase
public import Definitions.hex_e8.hex_17.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_CompleteCase
set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V]

theorem LeanPool.DrossFractionalTriangleDecomposition.degree_le_card_sub_one (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    G.degree u ≤ Fintype.card V - 1 := by sorry
