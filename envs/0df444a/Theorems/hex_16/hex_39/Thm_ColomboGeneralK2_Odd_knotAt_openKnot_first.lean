-- Prove2me | Theorems.hex_16.hex_39.Thm_ColomboGeneralK2_Odd_knotAt_openKnot_first
-- name    : ColomboGeneralK2.Odd.knotAt_openKnot_first
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:17:04.443964+00:00
-- url     : https://prove2.me/theorems/16392979-389c-4f6d-8422-1acd690012ae
-- title:
--   Odd: knot At open Knot first
-- statement:
--   The first open-vector entry is the left anchor.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L1332-L1340
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L1332-L1340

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

theorem ColomboGeneralK2.Odd.knotAt_openKnot_first {m : Nat} (D : TwoFanData m) [inst : NeZero (4 * m - 2)] :
    knotAt D.openKnot 0 = D.leftAnchor := by sorry
