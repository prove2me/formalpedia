-- Prove2me | Theorems.hex_2c.hex_98.Thm_P2M_GlobalTheory_T_lSeriesSummable_mul_divisorSum__5663451b0c95
-- name    : P2M_GlobalTheory_T_lSeriesSummable_mul_divisorSum__5663451b0c95
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T16:18:19.955788+00:00
-- url     : https://prove2.me/theorems/2c981200-f50d-5266-b65b-668eea2214c9
-- title:
--   P2 M Global Theory T l Series Summable mul divisor Sum  5663451b0c95: P2 M Global Theory T l Series Summable mul divisor Sum  5663451b0c95
-- statement:
--   The P2 M Global Theory T l Series Summable mul divisor Sum  5663451b0c95 construction uses the P2 M Global Theory T l Series Summable mul divisor Sum  5663451b0c95 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LSeriesSummableMulDivisorSumStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LSeriesSummableMulDivisorSumStatement.lean#L7-L8

import Mathlib
import Definitions.hex_78.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LSeriesSummableMulDivisorSum
import Mathlib
import Definitions.hex_4f.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SummableCardDivisorsSqDivOneAddRpowStatement
import Definitions.hex_08.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LSeriesSummableMulDivisorSumStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex Filter Topology
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_lSeriesSummable_mul_divisorSum__5663451b0c95 : ∀ (e : ℕ) (ψ θ g b : ℕ → ℂ) (s : ℝ), 1 ≤ e → 0 < s → (∀ n, ‖ψ n‖ ≤ 1 ∧ ‖θ n‖ ≤ 1) → (∀ t : ℝ, 0 < t → Summable fun n : ℕ => ‖g n‖ ^ 2 / (n : ℝ) ^ (((2 * e + 1 : ℕ) : ℝ) + t)) → (∀ n, n ≠ 0 → b n = ∑ p ∈ n.divisorsAntidiagonal, ψ p.1 * (p.1 : ℂ) ^ (e - 1) * θ p.2) → LSeriesSummable (fun n : ℕ => g n * b n) (((2 * (e : ℝ) + s : ℝ)) : ℂ) := by sorry

alias «GlobalTheory».«T».«lSeriesSummable_mul_divisorSum'» := P2M_GlobalTheory_T_lSeriesSummable_mul_divisorSum__5663451b0c95
