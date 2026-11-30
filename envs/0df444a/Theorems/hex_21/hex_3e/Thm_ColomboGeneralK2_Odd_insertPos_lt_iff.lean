-- Prove2me | Theorems.hex_21.hex_3e.Thm_ColomboGeneralK2_Odd_insertPos_lt_iff
-- name    : ColomboGeneralK2.Odd.insertPos_lt_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:47:26.784533+00:00
-- url     : https://prove2.me/theorems/213e4c4f-4d0e-4f11-9757-429cbb9bbb07
-- title:
--   Odd: insert Pos lt iff
-- statement:
--   For a monotone knot vector the knots below `τ` are exactly the initial
--   segment `{0, ..., insertPos K τ - 1}`.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineRefinement.lean#L73-L138
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineRefinement.lean#L73-L138

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Order.Interval.Finset.Fin
import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
import Definitions.hex_66.hex_77.Def_ColomboGeneralK2_OddStaircaseSupport
import Definitions.hex_be.hex_0d.Def_ColomboGeneralK2_OddBSplineRefinement
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section

theorem ColomboGeneralK2.Odd.insertPos_lt_iff {n : Nat} [NeZero n] {K : Fin n → ℝ} (hK : Monotone K)
    (τ : ℝ) (i : Fin n) :
    K i < τ ↔ (i : Nat) < insertPos K τ := by sorry
