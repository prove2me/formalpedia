-- Prove2me | Theorems.hex_11.hex_20.Thm_LeanPool_DrossFractionalTriangleDecomposition_k4count_cut_partition
-- name    : LeanPool.DrossFractionalTriangleDecomposition.k4count_cut_partition
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:27:16.145348+00:00
-- url     : https://prove2.me/theorems/1120545d-c434-5501-9d98-aaf47b2c79d4
-- title:
--   Dross Fractional Triangle Decomposition: k4count cut partition
-- statement:
--   The K₄ partners of an edge are partitioned by the cut.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/CutPartnerCount.lean#L26-L48
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/CutPartnerCount.lean#L26-L48

module
public import Definitions.hex_d6.hex_fa.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_CutCapacity
public import Mathlib.Tactic.Linarith
public import Definitions.hex_74.hex_4e.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_CutPartnerCount
set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem LeanPool.DrossFractionalTriangleDecomposition.k4count_cut_partition (G : SimpleGraph V) [DecidableRel G.Adj]
    {u v : V} (huv : G.Adj u v) (wΔ : ℝ)
    (C : Contrib.MaxFlowMinCut.Cut (drossNet G wΔ)) :
    numK4Through G u v =
      ((cutA G wΔ C).filter (fun e' => K4pair G (s(u, v)) e')).card +
      ((cutB G wΔ C).filter (fun e' => K4pair G (s(u, v)) e')).card := by sorry
