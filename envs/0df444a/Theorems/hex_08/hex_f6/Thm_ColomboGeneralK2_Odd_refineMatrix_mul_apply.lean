-- Prove2me | Theorems.hex_08.hex_f6.Thm_ColomboGeneralK2_Odd_refineMatrix_mul_apply
-- name    : ColomboGeneralK2.Odd.refineMatrix_mul_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:57:21.431168+00:00
-- url     : https://prove2.me/theorems/08f61c24-aa16-5c80-9c56-e7ad9e69841e
-- title:
--   Odd: refine Matrix mul apply
-- statement:
--   The product of a `refineMatrix` row with a matrix is the two-term Boehm blend.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L267-L275
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L267-L275

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_be.hex_0d.Def_ColomboGeneralK2_OddBSplineRefinement
import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
import Definitions.hex_39.hex_df.Def_ColomboGeneralK2_OddCriticalSplitBridge
import Definitions.hex_f0.hex_4d.Def_ColomboGeneralK2_OddTwoFanData
import Definitions.hex_65.hex_7f.Def_ColomboGeneralK2_OddBSplineCollocation
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section

theorem ColomboGeneralK2.Odd.refineMatrix_mul_apply {n : Nat} [NeZero n] (K : Fin n → ℝ) (τ : ℝ) (k : Nat)
    {c : Nat} (R' : Matrix (Fin (n - k)) (Fin c) ℝ) (i : Nat) (hi : i < n - k - 1)
    (hi0 : i < n - k) (hi1 : i + 1 < n - k) (j : Fin c) :
    (refineMatrix K τ k * R') ⟨i, hi⟩ j =
      aCoeff K τ i k * R' ⟨i, hi0⟩ j + bCoeff K τ i k * R' ⟨i + 1, hi1⟩ j := by sorry
