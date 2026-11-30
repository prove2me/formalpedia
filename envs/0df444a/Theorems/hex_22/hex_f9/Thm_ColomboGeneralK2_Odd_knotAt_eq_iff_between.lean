-- Prove2me | Theorems.hex_22.hex_f9.Thm_ColomboGeneralK2_Odd_knotAt_eq_iff_between
-- name    : ColomboGeneralK2.Odd.knotAt_eq_iff_between
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:40:28.094297+00:00
-- url     : https://prove2.me/theorems/22f95125-9f87-5775-b2ca-b4974d303224
-- title:
--   Odd: knot At eq iff between
-- statement:
--   In a monotone vector the τ entries form exactly the interval
--   [insertPos, insertPos + eqCount).
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L1020-L1027
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L1020-L1027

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

theorem ColomboGeneralK2.Odd.knotAt_eq_iff_between {n : Nat} [NeZero n] {K : Fin n → ℝ} (hK : Monotone K)
    (τ : ℝ) {j : Nat} (hjn : j < n) :
    knotAt K j = τ ↔ insertPos K τ ≤ j ∧ j < insertPos K τ + eqCount K τ := by sorry
