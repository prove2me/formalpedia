-- Prove2me | Theorems.hex_30.hex_f5.Thm_LeanPool_DrossFractionalTriangleDecomposition_handshake
-- name    : LeanPool.DrossFractionalTriangleDecomposition.handshake
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:23:33.453652+00:00
-- url     : https://prove2.me/theorems/30f54896-a08a-5f71-92fc-465963b621df
-- title:
--   Dross Fractional Triangle Decomposition: handshake
-- statement:
--   Summing the number of triangles through each edge counts each triangle three times.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/DrossNetwork.lean#L86-L96
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/DrossNetwork.lean#L86-L96

module
public import Definitions.hex_4d.hex_0a.Def_LeanPool_DrossFractionalTriangleDecomposition_Basic
public import Definitions.hex_b3.hex_fa.Def_LeanPool_MaxFlowMinCut
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Definitions.hex_cd.hex_05.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_DrossNetwork
set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [DecidableEq V]
variable [Fintype V]

theorem LeanPool.DrossFractionalTriangleDecomposition.handshake (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ e ∈ G.edgeFinset, triThrough G e = 3 * (G.cliqueFinset 3).card := by sorry
