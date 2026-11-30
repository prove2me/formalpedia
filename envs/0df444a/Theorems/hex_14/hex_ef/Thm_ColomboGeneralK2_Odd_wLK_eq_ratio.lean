-- Prove2me | Theorems.hex_14.hex_ef.Thm_ColomboGeneralK2_Odd_wLK_eq_ratio
-- name    : ColomboGeneralK2.Odd.wLK_eq_ratio
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:47:42.802839+00:00
-- url     : https://prove2.me/theorems/14efca11-eeee-4355-bba6-241bf3238197
-- title:
--   Odd: w LK eq ratio
-- statement:
--   The left weight as a bare ratio (zero-denominator is zero).
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineRefinement.lean#L441-L444
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineRefinement.lean#L441-L444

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

theorem ColomboGeneralK2.Odd.wLK_eq_ratio {n : Nat} [NeZero n] (K : Fin n → ℝ) (i k : Nat) (x : ℝ) :
    wLK K i k x = (x - knotAt K i) / (knotAt K (i + k + 1) - knotAt K i) := by sorry
