-- Prove2me | Theorems.hex_15.hex_00.Thm_ColomboGeneralK2_Odd_card_fin_between_cc
-- name    : ColomboGeneralK2.Odd.card_fin_between_cc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:40:13.030347+00:00
-- url     : https://prove2.me/theorems/1500988e-8ef4-54c3-9e6d-c46f9a29c8f8
-- title:
--   Odd: card fin between cc
-- statement:
--   The count of finite-ordinal entries in a closed index interval.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L904-L916
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L904-L916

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

theorem ColomboGeneralK2.Odd.card_fin_between_cc {n a b : Nat} (hab : a ≤ b) (hbn : b < n) :
    (Finset.univ.filter (fun i : Fin n => a ≤ (i : Nat) ∧ (i : Nat) ≤ b)).card = b + 1 - a := by sorry
