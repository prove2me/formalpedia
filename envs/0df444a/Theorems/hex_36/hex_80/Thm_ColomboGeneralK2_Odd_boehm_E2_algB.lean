-- Prove2me | Theorems.hex_36.hex_80.Thm_ColomboGeneralK2_Odd_boehm_E2_algB
-- name    : ColomboGeneralK2.Odd.boehm_E2_algB
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:57:08.764988+00:00
-- url     : https://prove2.me/theorems/3680b15a-4b26-4629-903b-d5126316031c
-- title:
--   Odd: boehm E2 alg B
-- statement:
--   Field identity for Boehm `E2`, band B.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineRefinement.lean#L602-L606
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineRefinement.lean#L602-L606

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

theorem ColomboGeneralK2.Odd.boehm_E2_algB (A B C D τ x : ℝ) (hCA : C - A ≠ 0) (hCB : C - B ≠ 0) (hDB : D - B ≠ 0) :
    (x - A) / (C - A) * ((C - τ) / (C - B)) + (D - x) / (D - B) * ((τ - B) / (C - B)) =
      (τ - A) / (C - A) * ((C - x) / (C - B)) + (D - τ) / (D - B) * ((x - B) / (C - B)) := by sorry
