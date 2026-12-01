-- Prove2me | Theorems.hex_0a.hex_98.Thm_LeanPool_DrossFractionalTriangleDecomposition_triThrough_bounds_delta
-- name    : LeanPool.DrossFractionalTriangleDecomposition.triThrough_bounds_delta
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:27:31.982327+00:00
-- url     : https://prove2.me/theorems/0a98cd59-dc35-5d93-8dab-05f85a8a6696
-- title:
--   Dross Fractional Triangle Decomposition: tri Through bounds delta
-- statement:
--   **Per-edge `Tₑ` bounds with an arbitrary deficiency `δ`.** `Tₑ ∈ [(1−2δ)n, n]` from
--   `codeg ≥ 2·minDegree − n ≥ (1−2δ)n`. Used in the ε-reparametrisation (tighter than `0.8n`).
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/CutDensity.lean#L144-L167
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/CutDensity.lean#L144-L167

module
public import Definitions.hex_74.hex_4e.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_CutPartnerCount
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Definitions.hex_d1.hex_2c.Def_LeanPool_DrossFractionalTriangleDecomposition_Internal_CutDensity
set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem LeanPool.DrossFractionalTriangleDecomposition.triThrough_bounds_delta (G : SimpleGraph V) [DecidableRel G.Adj] (δ : ℝ)
    (hδ_deg : (Fintype.card V : ℝ) - G.minDegree ≤ δ * Fintype.card V)
    {u v : V} (huv : G.Adj u v) :
    (1 - 2 * δ) * (Fintype.card V : ℝ) ≤ (triThrough G (s(u, v)) : ℝ)
      ∧ (triThrough G (s(u, v)) : ℝ) ≤ (Fintype.card V : ℝ) := by sorry
