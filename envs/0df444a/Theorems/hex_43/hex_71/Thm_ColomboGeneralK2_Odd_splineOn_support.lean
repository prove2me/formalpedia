-- Prove2me | Theorems.hex_43.hex_71.Thm_ColomboGeneralK2_Odd_splineOn_support
-- name    : ColomboGeneralK2.Odd.splineOn_support
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:43:32.059134+00:00
-- url     : https://prove2.me/theorems/43716b53-1ccd-4d4e-a6b9-5b69966792c5
-- title:
--   Odd: spline On support
-- statement:
--   Support: a nonzero B-spline value forces the half-open window.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L106-L129
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L106-L129

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Definitions.hex_dd.hex_c2.Def_ColomboGeneralK2_OddTwoFanKnotOrder
import Definitions.hex_a3.hex_58.Def_ColomboGeneralK2_OddDeBruijnSignatures
import Definitions.hex_c0.hex_b7.Def_ColomboGeneralK2_OddFiniteBSpline
set_option autoImplicit true
open scoped BigOperators
open ColomboGeneralK2 ColomboGeneralK2.Odd
noncomputable section

theorem ColomboGeneralK2.Odd.splineOn_support {n : Nat} [NeZero n] {K : Fin n → ℝ} (hK : Monotone K)
    (i k : Nat) (y : ℝ) (h : splineOn K i k y ≠ 0) :
    knotAt K i ≤ y ∧ y < knotAt K (i + k + 1) := by sorry
