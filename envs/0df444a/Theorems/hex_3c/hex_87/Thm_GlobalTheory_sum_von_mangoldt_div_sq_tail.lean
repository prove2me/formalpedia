-- Prove2me | Theorems.hex_3c.hex_87.Thm_GlobalTheory_sum_von_mangoldt_div_sq_tail
-- name    : GlobalTheory.sum_von_mangoldt_div_sq_tail
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-24T23:22:44.866201+00:00
-- url     : https://prove2.me/theorems/3c877380-ff80-47c9-8570-d87ed7b8b37c
-- title:
--   Global Theory: sum von mangoldt div sq tail
-- statement:
--   The Global Theory construction uses the sum von mangoldt div sq tail property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SumVonMangoldtDivSqTail.lean#L10-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SumVonMangoldtDivSqTail.lean#L10-L38

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_c5.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimePowerVonMangoldtSumBound
import Definitions.hex_d8.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeomIccOneLeTwoMulSub
import Definitions.hex_d8.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumVonMangoldtDivSqTail
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset ArithmeticFunction
open GlobalTheory

theorem GlobalTheory.sum_von_mangoldt_div_sq_tail
    (hψ : ∀ N : ℕ, ∑ n ∈ Icc 1 N, Λ n ≤ 2 * (N : ℝ)) (M : ℕ) (hM : 1 ≤ M) (N : ℕ) (hN : M ≤ N) :
    ∑ n ∈ Ioc M N, Λ n / (n : ℝ) ^ 2 ≤ (∑ n ∈ Icc 1 N, Λ n) / (N : ℝ) ^ 2 + 4 / M - 4 / N := by sorry
