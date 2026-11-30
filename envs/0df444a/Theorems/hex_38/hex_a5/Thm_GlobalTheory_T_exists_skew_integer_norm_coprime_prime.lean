-- Prove2me | Theorems.hex_38.hex_a5.Thm_GlobalTheory_T_exists_skew_integer_norm_coprime_prime
-- name    : GlobalTheory.T.exists_skew_integer_norm_coprime_prime
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T02:32:55.130285+00:00
-- url     : https://prove2.me/theorems/38a52dcc-479c-5023-820c-f64224794350
-- title:
--   T: exists skew integer norm coprime prime
-- statement:
--   The T construction uses the exists skew integer norm coprime prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsSkewIntegerNormCoprimePrimeStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsSkewIntegerNormCoprimePrimeStatement.lean#L6-L7

import Mathlib
import Definitions.hex_df.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSkewIntegerNormCoprimePrime
import Definitions.hex_ec.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowersMulZero
import Definitions.hex_c1.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSkewIntegerNormCoprimePrimeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.RadCov
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_skew_integer_norm_coprime_prime : ∀ (E : Type) [Field E] [NumberField E] [StarRing E], Formalism.HermitianLatticesTheory.IsCMUnram E → ∀ (ι : Type) [Fintype ι] (φ : ι → E →+* ℂ), Function.Bijective (fun v => InfinitePlace.mk (φ v)) → ∀ p : ℕ, p.Prime → ∃ (δ : 𝓞 E) (N : ℕ), star (δ : E) = -(δ : E) ∧ ¬ p ∣ N ∧ ∏ v, ‖φ v (δ : E)‖ ^ 2 = N := by sorry
