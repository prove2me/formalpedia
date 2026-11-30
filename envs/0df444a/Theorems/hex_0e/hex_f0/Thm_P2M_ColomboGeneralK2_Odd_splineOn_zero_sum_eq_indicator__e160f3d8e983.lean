-- Prove2me | Theorems.hex_0e.hex_f0.Thm_P2M_ColomboGeneralK2_Odd_splineOn_zero_sum_eq_indicator__e160f3d8e983
-- name    : P2M_ColomboGeneralK2_Odd_splineOn_zero_sum_eq_indicator__e160f3d8e983
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:55:40.972853+00:00
-- url     : https://prove2.me/theorems/0ef0115c-11c4-47f1-919b-ba726b056e05
-- title:
--   P2 M Colombo General K2 Odd spline On zero sum eq indicator  e160f3d8e983: P2 M Colombo General K2 Odd spline On zero sum eq indicator  e160f3d8e983
-- statement:
--   Degree-zero partition of unity, stated for a vector of length `n`.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L351-L399
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddFiniteBSpline.lean#L351-L399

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

theorem P2M_ColomboGeneralK2_Odd_splineOn_zero_sum_eq_indicator__e160f3d8e983 {n : Nat} [NeZero n] {K : Fin n → ℝ}
    (hK : Monotone K) (y : ℝ) :
    (∑ i : Fin (n - 1), splineOn K (i : Nat) 0 y) =
      if knotAt K 0 ≤ y ∧ y < knotAt K (n - 1) then 1 else 0 := by sorry

alias «ColomboGeneralK2».«Odd».«splineOn_zero_sum_eq_indicator'» := P2M_ColomboGeneralK2_Odd_splineOn_zero_sum_eq_indicator__e160f3d8e983
