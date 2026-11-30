-- Prove2me | solution 1 for GlobalTheory.T.prime_mul_card_places_le_card_over_kummer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:26:47.32823+00:00
-- url     : https://prove2.me/submissions/ec75cda9-c800-4f9b-8a91-e5e01e343f6c

import Mathlib
import Definitions.hex_ff.hex_99.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PrimeMulCardPlacesLeCardOverKummer
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_d5.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PrimeMulCardPlacesLeCardOverKummerStatement
import Theorems.hex_25.hex_de.Thm_GlobalTheory_CNorm_prime_mul_card_le_card_over


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.QNorm GlobalTheory.CNorm
open scoped WithZero TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p : ℕ) (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (ζ δ : F) (θ : E) (σ : E ≃ₐ[F] E), IsKum p ζ δ θ σ → ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (SE : Finset (HeightOneSpectrum (𝓞 E))), (∀ w : HeightOneSpectrum (𝓞 E), w ∈ SE ↔ w.under (𝓞 F) ∈ S) → p * S.card ≤ SE.card + (p - 1) * tNon p F δ S := by
  first | exact @GlobalTheory.CNorm.prime_mul_card_le_card_over | exact GlobalTheory.CNorm.prime_mul_card_le_card_over | (intros; apply GlobalTheory.CNorm.prime_mul_card_le_card_over <;> assumption)
end _root_.GlobalTheory.T
