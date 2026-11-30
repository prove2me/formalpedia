-- Prove2me | Theorems.hex_03.hex_d6.Thm_GlobalTheory_sum_rpow_sub_le
-- name    : GlobalTheory.sum_rpow_sub_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:08:26.859723+00:00
-- url     : https://prove2.me/theorems/03d6a63e-4c40-4c67-9203-fd90421c78ef
-- title:
--   Global Theory: sum rpow sub le
-- statement:
--   The Global Theory construction uses the sum rpow sub le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/OneSubSumLeProdOneSubRange.lean#L19-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/OneSubSumLeProdOneSubRange.lean#L19-L42

import Mathlib
import Definitions.hex_20.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneSubSumLeProdOneSubRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators
open GlobalTheory

theorem GlobalTheory.sum_rpow_sub_le (q : ℝ) (r : ℕ) (σ : ℝ) (hq : 2 ≤ q) (hσ : (r : ℝ) + 5 / 2 ≤ σ) :
    ∑ i ∈ Finset.range r, q ^ ((i : ℝ) - σ) ≤ 2 / q ^ 3 := by sorry
