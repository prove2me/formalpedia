-- Prove2me | Theorems.hex_3e.hex_4d.Thm_GlobalTheory_sum_log_div_sq_primes_block
-- name    : GlobalTheory.sum_log_div_sq_primes_block
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:41:59.291796+00:00
-- url     : https://prove2.me/theorems/3e4d9d7b-189e-5fb7-be86-5aec70d36db1
-- title:
--   Global Theory: sum log div sq primes block
-- statement:
--   The Global Theory construction uses the sum log div sq primes block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumLogDivSqPrimesTail.lean#L7-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumLogDivSqPrimesTail.lean#L7-L31

import Mathlib
import Definitions.hex_0b.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLogDivSqPrimesTail
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open GlobalTheory

theorem GlobalTheory.sum_log_div_sq_primes_block (B : ℝ) (n : ℕ) (hB : 1 ≤ B) :
    ∑ p ∈ (range (n + 1)).filter (fun p : ℕ => (p.Prime ∧ B < (p : ℝ)) ∧ (p : ℝ) ≤ 2 * B),
      Real.log p / (p : ℝ) ^ 2 ≤ 2 * Real.log 4 / B := by sorry
