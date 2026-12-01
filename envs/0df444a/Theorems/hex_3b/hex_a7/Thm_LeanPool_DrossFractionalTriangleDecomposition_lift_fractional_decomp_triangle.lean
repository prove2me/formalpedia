-- Prove2me | Theorems.hex_3b.hex_a7.Thm_LeanPool_DrossFractionalTriangleDecomposition_lift_fractional_decomp_triangle
-- name    : LeanPool.DrossFractionalTriangleDecomposition.lift_fractional_decomp_triangle
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:32:27.579131+00:00
-- url     : https://prove2.me/theorems/3ba7c00c-d360-5269-9c52-bfcf6d432140
-- title:
--   Dross Fractional Triangle Decomposition: lift fractional decomp triangle
-- statement:
--   The Dross Fractional Triangle Decomposition construction uses the lift fractional decomp triangle property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/PeelingLift.lean#L83-L121
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/PeelingLift.lean#L83-L121

module
public import Definitions.hex_b3.hex_f1.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_PeelingDegree
public import Mathlib.Tactic.NormNum
public import Definitions.hex_1a.hex_ea.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_PeelingLift
set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem LeanPool.DrossFractionalTriangleDecomposition.lift_fractional_decomp_triangle (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v w : V} (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w)
    (hdec : FractionalTriangleDecomp (G.deleteEdges (triEdges {u, v, w}))) :
    FractionalTriangleDecomp G := by sorry
