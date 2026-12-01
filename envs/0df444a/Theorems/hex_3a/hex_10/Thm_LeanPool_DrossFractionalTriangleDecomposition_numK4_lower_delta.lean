-- Prove2me | Theorems.hex_3a.hex_10.Thm_LeanPool_DrossFractionalTriangleDecomposition_numK4_lower_delta
-- name    : LeanPool.DrossFractionalTriangleDecomposition.numK4_lower_delta
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T20:27:30.868179+00:00
-- url     : https://prove2.me/theorems/3a10e2b8-cbc8-5369-a2d3-2c463e3dcaf1
-- title:
--   Dross Fractional Triangle Decomposition: num K4 lower delta
-- statement:
--   **A6 in real form, per edge, with an arbitrary deficiency `δ`.** Generalises `numK4_lower`:
--   for any `δ` bounding the max non-degree ratio (`n − minDegree ≤ δ·n`),
--   `Tₑ(Tₑ − δn) ≤ 2·numK4Through`.
--   Used with the tighter `δ = 1/10 − ε` in the ε-reparametrisation.
--
--   Source: https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/CutDensity.lean#L103-L125
-- source:
--   https://github.com/jtraverso/dross-fractional-triangle-decomposition/blob/7720b7b591e606d5a56f1d935d8be650dcbf6c6f/LeanPool/DrossFractionalTriangleDecomposition/Internal/CutDensity.lean#L103-L125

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

theorem LeanPool.DrossFractionalTriangleDecomposition.numK4_lower_delta (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : 9 * Fintype.card V ≤ 10 * G.minDegree) (δ : ℝ)
    (hδ_deg : (Fintype.card V : ℝ) - G.minDegree ≤ δ * Fintype.card V)
    {u v : V} (huv : G.Adj u v) :
    (triThrough G (s(u, v)) : ℝ) * ((triThrough G (s(u, v)) : ℝ) - δ * (Fintype.card V : ℝ))
      ≤ 2 * (numK4Through G u v : ℝ) := by sorry
