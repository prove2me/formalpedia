-- Prove2me | Theorems.hex_3c.hex_96.Thm_ColomboGeneralK2_Odd_refineList_isTotallyNonnegative
-- name    : ColomboGeneralK2.Odd.refineList_isTotallyNonnegative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:57:39.573602+00:00
-- url     : https://prove2.me/theorems/3c96d66a-36dc-4edf-bce5-1c622fe84470
-- title:
--   Odd: refine List is Totally Nonnegative
-- statement:
--   The product of the one-step refinement matrices is totally nonnegative.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L188-L215
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L188-L215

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

theorem ColomboGeneralK2.Odd.refineList_isTotallyNonnegative (L : List ℝ) {n : Nat} [NeZero n] (K : Fin n → ℝ)
    (hK : Monotone K) (k : Nat) : IsTotallyNonnegative (refineList L K k) := by sorry
