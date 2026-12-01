-- Prove2me | Theorems.hex_07.hex_a3.Thm_LeanPool_DrossFractionalTriangleDecomposition_source_saturated
-- name    : LeanPool.DrossFractionalTriangleDecomposition.source_saturated
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:23:47.069167+00:00
-- url     : https://prove2.me/theorems/07a3ffee-534f-57b9-b665-54f515cc3ce5
-- title:
--   Dross Fractional Triangle Decomposition: source saturated
-- statement:
--   If total source flow meets demand, every source arc is saturated.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/DrossNetwork.lean#L149-L167
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/DrossNetwork.lean#L149-L167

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

theorem LeanPool.DrossFractionalTriangleDecomposition.source_saturated (G : SimpleGraph V) [DecidableRel G.Adj] (wΔ : ℝ)
    (F : Contrib.MaxFlowMinCut.Flow (drossNet G wΔ)) (hF : F.value = demand G wΔ) :
    ∀ e : Sym2 V, F.f Ghat.src (Ghat.edge e) =
      max ((triThrough G e : ℝ) * wΔ - 1) 0 := by sorry
