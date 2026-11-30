-- Prove2me | Theorems.hex_3e.hex_75.Thm_GlobalTheory_T_exists_eq_prime_pow_mul_not_dvd_O0
-- name    : GlobalTheory.T.exists_eq_prime_pow_mul_not_dvd_O0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:19:22.326357+00:00
-- url     : https://prove2.me/theorems/3e75958c-a451-4ae7-a598-b866ba60629b
-- title:
--   T: exists eq prime pow mul not dvd O0
-- statement:
--   The T construction uses the exists eq prime pow mul not dvd O0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsEqPrimePowMulNotDvdCompletedLaurentStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsEqPrimePowMulNotDvdCompletedLaurentStatement.lean#L7-L8

import Mathlib
import Definitions.hex_19.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsEqPrimePowMulNotDvdCompletedLaurent
import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_48.hex_54.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsEqPrimePowMulNotDvdCompletedLaurentStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_eq_prime_pow_mul_not_dvd_O0 : ∀ (p : ℕ) [Fact p.Prime], ∀ x : O0 p, x ≠ 0 → ∃ (k : ℕ) (y : O0 p), x = (p : O0 p) ^ k * y ∧ ¬ (p : O0 p) ∣ y := by sorry
