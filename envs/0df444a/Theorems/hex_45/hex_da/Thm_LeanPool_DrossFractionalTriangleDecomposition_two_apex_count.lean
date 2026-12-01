-- Prove2me | Theorems.hex_45.hex_da.Thm_LeanPool_DrossFractionalTriangleDecomposition_two_apex_count
-- name    : LeanPool.DrossFractionalTriangleDecomposition.two_apex_count
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:24:46.809597+00:00
-- url     : https://prove2.me/theorems/45da60d5-b241-55a8-9b75-c3cf3d2aee4b
-- title:
--   Dross Fractional Triangle Decomposition: two apex count
-- statement:
--   A rooted K₄ pair contributes exactly two triangles over its first edge.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/DoubleCount.lean#L26-L108
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/DoubleCount.lean#L26-L108

module
public import Definitions.hex_4f.hex_10.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_FlowSaturation
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Definitions.hex_22.hex_be.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_DoubleCount
set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem LeanPool.DrossFractionalTriangleDecomposition.two_apex_count (G : SimpleGraph V) [DecidableRel G.Adj] (e e' : Sym2 V) :
    ((G.cliqueFinset 3).filter (fun t =>
      K4pair G e e' ∧ e ∈ triEdges t ∧
        ∃ v, v ∈ t ∧ v ∈ e' ∧ v ∉ e)).card =
      if K4pair G e e' then 2 else 0 := by sorry
