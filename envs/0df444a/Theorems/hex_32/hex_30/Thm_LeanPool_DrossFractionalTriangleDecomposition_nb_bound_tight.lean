-- Prove2me | Theorems.hex_32.hex_30.Thm_LeanPool_DrossFractionalTriangleDecomposition_nb_bound_tight
-- name    : LeanPool.DrossFractionalTriangleDecomposition.nb_bound_tight
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:30:45.029446+00:00
-- url     : https://prove2.me/theorems/3230afac-fa99-5d87-85e5-0c03b8879d2d
-- title:
--   Dross Fractional Triangle Decomposition: nb bound tight
-- statement:
--   Without a triangle whose three vertices have degree at least
--   `minDegree + 2`, the number of such vertices is at most twice the
--   deficiency minus four, provided the deficiency is at least two.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/HighDegreeCount.lean#L60-L114
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/HighDegreeCount.lean#L60-L114

module
public import Definitions.hex_4a.hex_63.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_SmallCase
public import Definitions.hex_6e.hex_31.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_HighDegreeCount
set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V]

theorem LeanPool.DrossFractionalTriangleDecomposition.nb_bound_tight (G : SimpleGraph V) [DecidableRel G.Adj]
    (_h : 9 * Fintype.card V ≤ 10 * G.minDegree)
    (_hn20 : 20 ≤ Fintype.card V)
    (hdef2 : 2 ≤ Fintype.card V - G.minDegree)
    (hNoHDT : ∀ u v w : V, G.Adj u v → G.Adj u w → G.Adj v w →
      G.minDegree + 2 ≤ G.degree u → G.minDegree + 2 ≤ G.degree v →
      G.minDegree + 2 ≤ G.degree w → False) :
    (Finset.univ.filter (fun v => G.minDegree + 2 ≤ G.degree v)).card
      ≤ 2 * (Fintype.card V - G.minDegree) - 4 := by sorry
