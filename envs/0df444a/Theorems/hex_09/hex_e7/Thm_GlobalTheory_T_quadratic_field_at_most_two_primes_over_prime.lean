-- Prove2me | Theorems.hex_09.hex_e7.Thm_GlobalTheory_T_quadratic_field_at_most_two_primes_over_prime
-- name    : GlobalTheory.T.quadratic_field_at_most_two_primes_over_prime
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:39:12.486981+00:00
-- url     : https://prove2.me/theorems/09e776cb-dd75-46f9-bb47-37a629cd939a
-- title:
--   T: quadratic field at most two primes over prime
-- statement:
--   The T construction uses the quadratic field at most two primes over prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/QuadraticAtMostTwoPrimesOverStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/QuadraticAtMostTwoPrimesOverStatement.lean#L6-L7

import Mathlib
import Definitions.hex_6b.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuadraticAtMostTwoPrimesOver
import Mathlib
import Definitions.hex_06.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuadraticAtMostTwoPrimesOverStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.quadratic_field_at_most_two_primes_over_prime : ∀ (K : Type) [Field K] [NumberField K], Module.finrank ℚ K = 2 → ∀ (q : ℕ), q.Prime → ∀ P₁ P₂ P₃ : HeightOneSpectrum (𝓞 K), ((q : ℕ) : 𝓞 K) ∈ P₁.asIdeal → ((q : ℕ) : 𝓞 K) ∈ P₂.asIdeal → ((q : ℕ) : 𝓞 K) ∈ P₃.asIdeal → P₁ = P₂ ∨ P₁ = P₃ ∨ P₂ = P₃ := by sorry
