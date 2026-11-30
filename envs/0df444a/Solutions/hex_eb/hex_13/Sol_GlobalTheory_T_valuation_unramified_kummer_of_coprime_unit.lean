-- Prove2me | solution 1 for GlobalTheory.T.valuation_unramified_kummer_of_coprime_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:18:09.429665+00:00
-- url     : https://prove2.me/submissions/5e0dd688-ab04-46d1-8c07-fce91c72a857

import Mathlib
import Definitions.hex_24.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ValuationUnramifiedKummerOfCoprimeUnit
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_MemPowSub
import Definitions.hex_0e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ValuationUnramifiedKummerOfCoprimeUnitStatement
import Theorems.hex_35.hex_7b.Thm_GlobalTheory_CNorm_kummer_valuation_unramified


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
theorem _root_.solution : ∀ (p : ℕ) (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (ζ δ : F) (θ : E) (σ : E ≃ₐ[F] E), IsKum p ζ δ θ σ → ∀ w : HeightOneSpectrum (𝓞 E), (w.under (𝓞 F)).valuation F (p : F) = 1 → (w.under (𝓞 F)).valuation F δ = 1 → ∀ x : F, w.valuation E (algebraMap F E x) = (w.under (𝓞 F)).valuation F x := by
  first | exact @GlobalTheory.CNorm.kummer_valuation_unramified | exact GlobalTheory.CNorm.kummer_valuation_unramified | (intros; apply GlobalTheory.CNorm.kummer_valuation_unramified <;> assumption)
end _root_.GlobalTheory.T
