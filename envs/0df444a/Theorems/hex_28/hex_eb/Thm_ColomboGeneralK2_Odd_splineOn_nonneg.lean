-- Prove2me | Theorems.hex_28.hex_eb.Thm_ColomboGeneralK2_Odd_splineOn_nonneg
-- name    : ColomboGeneralK2.Odd.splineOn_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:55:05.376689+00:00
-- url     : https://prove2.me/theorems/28ebf4b0-7df0-5cdc-a3e8-0b317dc1048a
-- title:
--   Odd: spline On nonneg
-- statement:
--   Entrywise nonnegativity of the normalized B-splines.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L167-L212
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L167-L212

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

theorem ColomboGeneralK2.Odd.splineOn_nonneg {n : Nat} [NeZero n] {K : Fin n → ℝ} (hK : Monotone K)
    (i k : Nat) (y : ℝ) : 0 ≤ splineOn K i k y := by sorry
