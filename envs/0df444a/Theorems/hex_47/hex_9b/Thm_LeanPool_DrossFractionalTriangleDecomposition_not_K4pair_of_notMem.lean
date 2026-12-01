-- Prove2me | Theorems.hex_47.hex_9b.Thm_LeanPool_DrossFractionalTriangleDecomposition_not_K4pair_of_notMem
-- name    : LeanPool.DrossFractionalTriangleDecomposition.not_K4pair_of_notMem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:24:42.212288+00:00
-- url     : https://prove2.me/theorems/479b32b9-4210-4a52-a8aa-2b0f1cc6e962
-- title:
--   Dross Fractional Triangle Decomposition: not K4pair of not Mem
-- statement:
--   A non-edge is in no rooted-K₄ pair.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/FlowSaturation.lean#L84-L92
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/FlowSaturation.lean#L84-L92

module
public import Definitions.hex_cd.hex_05.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_DrossNetwork
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Definitions.hex_4f.hex_10.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_FlowSaturation
set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [DecidableEq V]

theorem LeanPool.DrossFractionalTriangleDecomposition.not_K4pair_of_notMem (G : SimpleGraph V) [DecidableRel G.Adj]
    [Fintype V] {e : Sym2 V} (he : e ∉ G.edgeFinset) (e' : Sym2 V) :
    ¬ K4pair G e e' := by sorry
