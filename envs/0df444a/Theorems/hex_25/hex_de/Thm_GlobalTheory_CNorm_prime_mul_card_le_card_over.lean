-- Prove2me | Theorems.hex_25.hex_de.Thm_GlobalTheory_CNorm_prime_mul_card_le_card_over
-- name    : GlobalTheory.CNorm.prime_mul_card_le_card_over
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:38:34.595888+00:00
-- url     : https://prove2.me/theorems/25dee2b8-8587-5ff5-acb4-f80739c09933
-- title:
--   CNorm: prime mul card le card over
-- statement:
--   The CNorm construction uses the prime mul card le card over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/PrimeMulCardPlacesLeCardOverKummer.lean#L12-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/PrimeMulCardPlacesLeCardOverKummer.lean#L12-L59

import Mathlib
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_42.hex_22.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HeightOneSpectrumPlacesOverFiniteSet
import Definitions.hex_8b.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_KummerGalois
import Definitions.hex_d8.hex_22.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_TwoPlacesOfEmbeddings
import Definitions.hex_0e.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_NcardPlacesOverEqOfPrimeDegree
import Definitions.hex_ff.hex_99.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PrimeMulCardPlacesLeCardOverKummer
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
open GlobalTheory GlobalTheory.CNorm

theorem GlobalTheory.CNorm.prime_mul_card_le_card_over : ∀ (p : ℕ) (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (ζ δ : F) (θ : E) (σ : E ≃ₐ[F] E), IsKum p ζ δ θ σ → ∀ (S : Finset (HeightOneSpectrum (𝓞 F))) (SE : Finset (HeightOneSpectrum (𝓞 E))), (∀ w : HeightOneSpectrum (𝓞 E), w ∈ SE ↔ w.under (𝓞 F) ∈ S) → p * S.card ≤ SE.card + (p - 1) * tNon p F δ S := by sorry
