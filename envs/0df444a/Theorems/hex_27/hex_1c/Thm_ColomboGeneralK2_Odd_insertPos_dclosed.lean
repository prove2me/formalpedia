-- Prove2me | Theorems.hex_27.hex_1c.Thm_ColomboGeneralK2_Odd_insertPos_dclosed
-- name    : ColomboGeneralK2.Odd.insertPos_dclosed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:56:05.088857+00:00
-- url     : https://prove2.me/theorems/271c21d6-3aaa-5b41-91f1-44a1a881e988
-- title:
--   Odd: insert Pos dclosed
-- statement:
--   The knots strictly below `τ` form a downward-closed set.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineRefinement.lean#L67-L69
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineRefinement.lean#L67-L69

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

theorem ColomboGeneralK2.Odd.insertPos_dclosed {n : Nat} [NeZero n] {K : Fin n → ℝ} (hK : Monotone K)
    {i j : Fin n} (hj : K j < τ) (hij : i ≤ j) : K i < τ := by sorry
