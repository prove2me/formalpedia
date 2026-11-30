-- Prove2me | solution 1 for GlobalTheory.T.dvr_map_of_codim_one_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:22:32.141842+00:00
-- url     : https://prove2.me/submissions/ef319965-d20f-4676-95b6-fbd9d7e871ee

import Mathlib
import Definitions.hex_04.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvrMapOfCodimOnePrime
import Mathlib
import Definitions.hex_06.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvrMapOfCodimOnePrimeStatement
import Theorems.hex_e8.hex_cc.Thm_GlobalTheory_trait_unramified_of_prime_below


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {A R W : Type} [CommRing A] [CommRing R] [IsDomain R] [CommRing W] [IsDomain W] [IsLocalRing W] (φ : A →+* R) (Q : Ideal R) [Q.IsPrime], IsDiscreteValuationRing (Localization.AtPrime Q) → (Q.comap φ).map ((algebraMap R (Localization.AtPrime Q)).comp φ) = maximalIdeal (Localization.AtPrime Q) → ∀ (ϖ : W), Irreducible ϖ → maximalIdeal W = Ideal.span {ϖ} → ∀ g : R →+* W, (∀ r, r ∉ Q → IsUnit (g r)) → (∃ π ∈ Q, Associated (g π) ϖ) → (Q.comap φ).map (g.comp φ) = maximalIdeal W ∧ (maximalIdeal W).comap g = Q := by
  first | exact @GlobalTheory.trait_unramified_of_prime_below | exact GlobalTheory.trait_unramified_of_prime_below | (intros; apply GlobalTheory.trait_unramified_of_prime_below <;> assumption)
end _root_.GlobalTheory.T
