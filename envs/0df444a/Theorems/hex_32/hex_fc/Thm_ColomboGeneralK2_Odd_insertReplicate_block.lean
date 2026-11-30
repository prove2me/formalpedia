-- Prove2me | Theorems.hex_32.hex_fc.Thm_ColomboGeneralK2_Odd_insertReplicate_block
-- name    : ColomboGeneralK2.Odd.insertReplicate_block
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T01:38:26.026139+00:00
-- url     : https://prove2.me/theorems/32fc7048-237c-5e24-9292-539cb8ab8b53
-- title:
--   Odd: insert Replicate block
-- statement:
--   The Odd construction uses the insert Replicate block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L460-L551
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/OddBSplineCollocation.lean#L460-L551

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

theorem ColomboGeneralK2.Odd.insertReplicate_block {n : Nat} [NeZero n] {K : Fin n → ℝ} (hK : Monotone K)
    (τ : ℝ) (t : Nat) {μ : Nat} (hμlen : insertPos K τ + μ ≤ n)
    (hμflat : ∀ j, insertPos K τ ≤ j → j < insertPos K τ + μ → knotAt K j = τ)
    (hμlt : 0 < insertPos K τ → knotAt K (insertPos K τ - 1) < τ)
    (hμgt : insertPos K τ + μ < n → τ < knotAt K (insertPos K τ + μ)) :
    (∀ j, insertPos K τ ≤ j → j < insertPos K τ + μ + t →
      knotAt (insertList (List.replicate t τ) K) j = τ) ∧
    (0 < insertPos K τ →
      knotAt (insertList (List.replicate t τ) K) (insertPos K τ - 1) < τ) ∧
    (insertPos K τ + μ + t < n + t →
      τ < knotAt (insertList (List.replicate t τ) K) (insertPos K τ + μ + t)) := by sorry
