-- Prove2me | solution 1 for LeanPool.DrossFractionalTriangleDecomposition.triThrough_bounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T20:28:15.23195+00:00
-- url     : https://prove2.me/submissions/2e51714a-af4e-4878-bd3a-413549dfc3c1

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
public import Theorems.hex_88.hex_57.Thm_LeanPool_DrossFractionalTriangleDecomposition_codeg_ge_of_dense
public import Theorems.hex_70.hex_d1.Thm_LeanPool_DrossFractionalTriangleDecomposition_triThrough_edge


set_option autoImplicit true
@[expose] public section
open LeanPool LeanPool.DrossFractionalTriangleDecomposition
open SimpleGraph Finset
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace LeanPool.DrossFractionalTriangleDecomposition
theorem _root_.solution (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : 9 * Fintype.card V ≤ 10 * G.minDegree) {u v : V} (huv : G.Adj u v) :
    (8 / 10) * (Fintype.card V : ℝ) ≤ (triThrough G (s(u, v)) : ℝ)
      ∧ (triThrough G (s(u, v)) : ℝ) ≤ (Fintype.card V : ℝ) := by
  rw [triThrough_edge G huv]
  refine ⟨?_, ?_⟩
  · have hc : (8 : ℝ) * Fintype.card V ≤ 10 * codeg G u v := by
      exact_mod_cast codeg_ge_of_dense G h u v
    linarith
  · have hc : codeg G u v ≤ Fintype.card V := by
      rw [codeg]; exact le_trans (Finset.card_le_univ _) (le_of_eq Finset.card_univ)
    exact_mod_cast hc
end LeanPool.DrossFractionalTriangleDecomposition
