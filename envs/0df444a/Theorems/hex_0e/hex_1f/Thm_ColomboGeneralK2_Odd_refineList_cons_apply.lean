-- Prove2me | Theorems.hex_0e.hex_1f.Thm_ColomboGeneralK2_Odd_refineList_cons_apply
-- name    : ColomboGeneralK2.Odd.refineList_cons_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:57:43.284924+00:00
-- url     : https://prove2.me/theorems/0e1ff611-a2ea-448f-b4d2-852497e7c96d
-- title:
--   Odd: refine List cons apply
-- statement:
--   One step of the product refinement matrix: the row at the head of the
--   insertion list.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L295-L330
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L295-L330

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

theorem ColomboGeneralK2.Odd.refineList_cons_apply {n : Nat} [NeZero n] (K : Fin n → ℝ) (τ : ℝ) (L' : List ℝ)
    (k i : Nat) (hi : i < n - k - 1)
    (hiL : i < (n + 1) - k - 1) (hiR : i + 1 < (n + 1) - k - 1)
    (j : Fin ((n + 1) + L'.length - k - 1))
    (hj' : (j : Nat) < n + (τ :: L').length - k - 1) :
    refineList (τ :: L') K k ⟨i, hi⟩ ⟨(j : Nat), hj'⟩ =
      aCoeff K τ i k * refineList L' (insertKnot K τ) k ⟨i, hiL⟩ j +
        bCoeff K τ i k * refineList L' (insertKnot K τ) k ⟨i + 1, hiR⟩ j := by sorry
