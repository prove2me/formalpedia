-- Prove2me | Theorems.hex_1e.hex_fa.Thm_GlobalTheory_T_not_isUnramifiedAt_of_sq_eq_neg_prime
-- name    : GlobalTheory.T.not_isUnramifiedAt_of_sq_eq_neg_prime
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T01:33:08.761948+00:00
-- url     : https://prove2.me/theorems/1efa1728-4f00-5f6f-90cd-beedcba20c4c
-- title:
--   T: not is Unramified At of sq eq neg prime
-- statement:
--   The T construction uses the not is Unramified At of sq eq neg prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NotIsUnramifiedAtOfSqEqNegPrimeStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/NotIsUnramifiedAtOfSqEqNegPrimeStatement.lean#L7-L8

import Mathlib
import Definitions.hex_88.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NotIsUnramifiedAtOfSqEqNegPrime
import Mathlib
import Definitions.hex_91.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NotSqMulUnit
import Definitions.hex_de.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NotIsUnramifiedAtOfSqEqNegPrimeStatement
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

theorem GlobalTheory.T.not_isUnramifiedAt_of_sq_eq_neg_prime : ∀ (E K : Type) [Field E] [NumberField E] [Field K] [NumberField K] [Algebra E K] (p : ℕ), p.Prime → ¬ (p : ℤ) ∣ discr E → ∀ δ : K, δ ^ 2 = -(p : K) → ∀ w : HeightOneSpectrum (𝓞 K), (p : 𝓞 K) ∈ w.asIdeal → ¬ Algebra.IsUnramifiedAt (𝓞 E) w.asIdeal := by sorry
