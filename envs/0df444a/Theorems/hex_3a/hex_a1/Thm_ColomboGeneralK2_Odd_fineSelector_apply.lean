-- Prove2me | Theorems.hex_3a.hex_a1.Thm_ColomboGeneralK2_Odd_fineSelector_apply
-- name    : ColomboGeneralK2.Odd.fineSelector_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:17:10.337928+00:00
-- url     : https://prove2.me/theorems/3aa17ee4-6747-4f5b-8b67-b927ea5c1a5c
-- title:
--   Odd: fine Selector apply
-- statement:
--   The degree m-2 B-spline at a sample is the selector at the block start.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L1487-L1541
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L1487-L1541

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

theorem ColomboGeneralK2.Odd.fineSelector_apply {m : Nat} (D : TwoFanData m) (x : Fin (2 * m) → ℝ)
    [instN : NeZero (4 * m - 2 + 2 * m * (m - 1))]
    (hx : StrictMono x) (hinside : SamplesInsideAnchors D x) (r : Fin (2 * m)) (j : Nat)
    (hj : j + (m - 2) + 1 ≤ 4 * m - 2 + 2 * m * (m - 1)) :
    splineOn (fineKnotVector D x) j (m - 2) (x r) = if j = fineSelectorVal D x r then 1 else 0 := by sorry
