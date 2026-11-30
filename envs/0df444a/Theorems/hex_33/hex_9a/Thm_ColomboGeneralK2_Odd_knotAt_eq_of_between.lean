-- Prove2me | Theorems.hex_33.hex_9a.Thm_ColomboGeneralK2_Odd_knotAt_eq_of_between
-- name    : ColomboGeneralK2.Odd.knotAt_eq_of_between
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:50:37.793525+00:00
-- url     : https://prove2.me/theorems/339a7aec-6047-4a66-809a-44347ffc9778
-- title:
--   Odd: knot At eq of between
-- statement:
--   In a monotone vector, entries in [insertPos, insertPos + eqCount) are τ.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L919-L951
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L919-L951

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

theorem ColomboGeneralK2.Odd.knotAt_eq_of_between {n : Nat} [NeZero n] {K : Fin n → ℝ} (hK : Monotone K)
    (τ : ℝ) {j : Nat} (hp : insertPos K τ ≤ j)
    (hj : j < insertPos K τ + eqCount K τ) (hjn : j < n) : knotAt K j = τ := by sorry
