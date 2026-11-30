-- Prove2me | Theorems.hex_42.hex_64.Thm_GlobalTheory_HybridLargeSieve_hybrid_large_sieve
-- name    : GlobalTheory.HybridLargeSieve.hybrid_large_sieve
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:42:29.251079+00:00
-- url     : https://prove2.me/theorems/4264a948-23cb-4420-9e1c-8a7e17a2d893
-- title:
--   Hybrid Large Sieve: hybrid large sieve
-- statement:
--   The Hybrid Large Sieve construction uses the hybrid large sieve property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/HybridLargeSieve.lean#L127-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/HybridLargeSieve.lean#L127-L203

import Mathlib
import Definitions.hex_93.hex_58.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IntegralNormSqLp
import Definitions.hex_23.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MultiplicativeLargeSieveStatement
import Definitions.hex_35.hex_55.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HybridLargeSieve
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex DirichletCharacter ArithmeticFunction MeasureTheory
open GlobalTheory GlobalTheory.HybridLargeSieve

theorem GlobalTheory.HybridLargeSieve.hybrid_large_sieve : ∃ C : ℝ, 0 < C ∧ ∀ (Q N : ℕ) (a : ℕ → ℂ) (T : ℝ), 1 ≤ Q → 1 ≤ T →
    ∑ q ∈ Finset.range Q, ∑ᶠ χ ∈ {χ : DirichletCharacter ℂ (q + 1) | χ.IsPrimitive},
      (∫ t in (-T)..T, ‖∑ n ∈ Finset.Icc 1 N,
        a n * χ (n : ZMod (q + 1)) * (n : ℂ) ^ (-(t * I))‖ ^ 2) ≤
      C * ∑ n ∈ Finset.Icc 1 N, ((Q : ℝ) ^ 2 * T + n) * ‖a n‖ ^ 2 := by sorry
