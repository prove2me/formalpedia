-- Prove2me | Theorems.hex_13.hex_6e.Thm_ColomboGeneralK2_Odd_fineSampleAnchor_lt_length
-- name    : ColomboGeneralK2.Odd.fineSampleAnchor_lt_length
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:51:07.394143+00:00
-- url     : https://prove2.me/theorems/136ecc19-94f0-51bc-a55e-cce1928f73eb
-- title:
--   Odd: fine Sample Anchor lt length
-- statement:
--   The fine anchor sits strictly below the fine length.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L1343-L1361
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L1343-L1361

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

theorem ColomboGeneralK2.Odd.fineSampleAnchor_lt_length {m : Nat} (D : TwoFanData m) (x : Fin (2 * m) → ℝ)
    (hx : StrictMono x) (hinside : SamplesInsideAnchors D x) (r : Fin (2 * m)) :
    fineSampleAnchor D x r + fineSampleEqCount D x r + (m - 1) ≤
      4 * m - 2 + 2 * m * (m - 1) - 1 := by sorry
