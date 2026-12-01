-- Prove2me | Theorems.hex_36.hex_14.Thm_LeanPool_DrossFractionalTriangleDecomposition_convex_avg
-- name    : LeanPool.DrossFractionalTriangleDecomposition.convex_avg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:27:30.814163+00:00
-- url     : https://prove2.me/theorems/3614fd32-9d32-556b-8346-03052852be13
-- title:
--   Dross Fractional Triangle Decomposition: convex avg
-- statement:
--   **Convex averaging (finite Jensen for `T ↦ T(T − c₀)`).** For a nonempty finite `A`, the sum
--   of `T e (T e − c₀)` dominates `|A|` times `T_A (T_A − c₀)` with `T_A` the average. (Proved via
--   Cauchy–Schwarz; the linear part cancels exactly.)
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/CutDensity.lean#L34-L54
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/CutDensity.lean#L34-L54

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

theorem LeanPool.DrossFractionalTriangleDecomposition.convex_avg {α : Type*} {A : Finset α} (hA : A.Nonempty) (T : α → ℝ) (c₀ : ℝ) :
    (A.card : ℝ) * ((∑ e ∈ A, T e / A.card) * ((∑ e ∈ A, T e / A.card) - c₀))
      ≤ ∑ e ∈ A, T e * (T e - c₀) := by sorry
