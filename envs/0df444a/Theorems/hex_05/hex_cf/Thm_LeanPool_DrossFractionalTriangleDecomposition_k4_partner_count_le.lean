-- Prove2me | Theorems.hex_05.hex_cf.Thm_LeanPool_DrossFractionalTriangleDecomposition_k4_partner_count_le
-- name    : LeanPool.DrossFractionalTriangleDecomposition.k4_partner_count_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:25:09.465402+00:00
-- url     : https://prove2.me/theorems/05cf42ed-9c50-5f48-9f37-329b45edc7c6
-- title:
--   Dross Fractional Triangle Decomposition: k4 partner count le
-- statement:
--   For one edge of a triangle, the number of eligible rooted K₄ partners is at
--   most the minimum degree minus one, provided the triangle has a vertex of degree
--   at most the minimum degree plus one.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/K4PartnerCount.lean#L28-L162
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/K4PartnerCount.lean#L28-L162

module
public import Definitions.hex_4a.hex_50.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_TriangleWeight
public import Aesop
public import Definitions.hex_07.hex_ee.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_K4PartnerCount
set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem LeanPool.DrossFractionalTriangleDecomposition.k4_partner_count_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : Finset V) (ht : t ∈ G.cliqueFinset 3)
    (z : V) (hzt : z ∈ t) (hzdeg : G.degree z ≤ G.minDegree + 1) :
    ∀ e ∈ triEdges t,
      (((Finset.univ : Finset (Sym2 V)).filter
        (fun e' => K4pair G e e' ∧ ∃ v, v ∈ t ∧ v ∈ e' ∧ v ∉ e)).card : ℝ)
        ≤ (G.minDegree : ℝ) - 1 := by sorry
