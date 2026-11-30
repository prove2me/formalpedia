-- Prove2me | Theorems.hex_38.hex_c1.Thm_ColomboGeneralK2_Odd_boehm_E2
-- name    : ColomboGeneralK2.Odd.boehm_E2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:56:58.590238+00:00
-- url     : https://prove2.me/theorems/38c15cc9-11f8-5582-9ff0-4b139a67ac14
-- title:
--   Odd: boehm E2
-- statement:
--   The cross-coefficient identity `E2`.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineRefinement.lean#L615-L824
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineRefinement.lean#L615-L824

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

theorem ColomboGeneralK2.Odd.boehm_E2 {n : Nat} [NeZero n] {K : Fin n → ℝ} (hK : Monotone K) (τ : ℝ)
    (i k : Nat) (x : ℝ) (hbound : i + k + 3 ≤ n) :
    wLK K i k x * bCoeff K τ i k + wRK K i k x * aCoeff K τ (i + 1) k =
      aCoeff K τ i (k + 1) * wRK (insertKnot K τ) i k x +
        bCoeff K τ i (k + 1) * wLK (insertKnot K τ) (i + 1) k x := by sorry
