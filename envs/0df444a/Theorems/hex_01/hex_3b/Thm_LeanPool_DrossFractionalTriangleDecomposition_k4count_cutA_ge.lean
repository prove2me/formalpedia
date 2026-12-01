-- Prove2me | Theorems.hex_01.hex_3b.Thm_LeanPool_DrossFractionalTriangleDecomposition_k4count_cutA_ge
-- name    : LeanPool.DrossFractionalTriangleDecomposition.k4count_cutA_ge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:27:17.320498+00:00
-- url     : https://prove2.me/theorems/013b2bb4-09ab-58b1-ac54-c8b21478cd65
-- title:
--   Dross Fractional Triangle Decomposition: k4count cut A ge
-- statement:
--   A B-side edge has at least its total partner count minus |B| partners in A.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/CutPartnerCount.lean#L70-L86
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/CutPartnerCount.lean#L70-L86

module
public import Definitions.hex_d6.hex_fa.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_CutCapacity
public import Mathlib.Tactic.Linarith
public import Definitions.hex_74.hex_4e.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_CutPartnerCount
set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem LeanPool.DrossFractionalTriangleDecomposition.k4count_cutA_ge (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (huv : G.Adj u v) (wΔ : ℝ)
    (C : Contrib.MaxFlowMinCut.Cut (drossNet G wΔ)) :
    (numK4Through G u v : ℝ) - ((cutB G wΔ C).card : ℝ) ≤
      (((cutA G wΔ C).filter (fun e' => K4pair G (s(u, v)) e')).card : ℝ) := by sorry
