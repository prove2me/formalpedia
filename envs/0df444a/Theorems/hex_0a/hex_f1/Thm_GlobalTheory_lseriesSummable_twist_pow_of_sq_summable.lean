-- Prove2me | Theorems.hex_0a.hex_f1.Thm_GlobalTheory_lseriesSummable_twist_pow_of_sq_summable
-- name    : GlobalTheory.lseriesSummable_twist_pow_of_sq_summable
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:33:33.939393+00:00
-- url     : https://prove2.me/theorems/0af1ec16-4e1c-4905-9a79-628670bee8ef
-- title:
--   Global Theory: lseries Summable twist pow of sq summable
-- statement:
--   The Global Theory construction uses the lseries Summable twist pow of sq summable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LseriesSummableTwistPowOfSqSummable.lean#L6-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LseriesSummableTwistPowOfSqSummable.lean#L6-L50

import Mathlib
import Definitions.hex_b5.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LseriesSummableTwistPowOfSqSummable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex Filter Topology
open GlobalTheory

theorem GlobalTheory.lseriesSummable_twist_pow_of_sq_summable :
    ∀ (e : ℕ) (ψ g : ℕ → ℂ) (s : ℝ), 1 ≤ e → 0 < s → (∀ n, ‖ψ n‖ ≤ 1) → (∀ t : ℝ, 0 < t → Summable fun n : ℕ => ‖g n‖ ^ 2 / (n : ℝ) ^ (((2 * e + 1 : ℕ) : ℝ) + t)) → LSeriesSummable (fun n : ℕ => ψ n * (n : ℂ) ^ (e - 1) * g n) (((2 * (e : ℝ) + s : ℝ)) : ℂ) := by sorry
