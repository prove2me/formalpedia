-- Prove2me | solution 1 for GlobalTheory.ToricDenomBridge.finrank_le_of_isCMType
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T05:31:24.404455+00:00
-- url     : https://prove2.me/submissions/d7f6d356-7561-45de-96bb-296e35e64eca

import Mathlib
import Definitions.hex_78.hex_e3.Def_Development_AutomorphicArithmetic_WeightCongruences_ProdCMTypeEmbeddingsRootOfUnityEqOne
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_3b.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_BoundedDenominatorsOfBeta
import Definitions.hex_53.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_VpBounds
import Definitions.hex_7d.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ClassTermBoundBetaOfToricDenominator
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions GlobalTheory.CMVal GlobalTheory.IndefiniteRowSideFullHecke.ClassZetaValuationBounds
open GlobalTheory GlobalTheory.ToricDenomBridge
variable {R : Ranks} (H : Host R)
namespace GlobalTheory.ToricDenomBridge
theorem _root_.solution {E : Type} [Field E] [NumberField E] {I : Type} [Fintype I] {φ : I → E →+* ℂ}
    (h : IsCMType φ) : Module.finrank ℚ E ≤ 2 * Fintype.card I := by
  have := Fintype.card_le_of_surjective (Sum.elim φ fun i => ComplexEmbedding.conjugate (φ i)) fun σ => by
    obtain ⟨i, hi | hi, -⟩ := h σ
    · exact ⟨Sum.inl i, hi.symm⟩
    · exact ⟨Sum.inr i, hi.symm⟩
  rwa [Embeddings.card, Fintype.card_sum, ← two_mul] at this
end GlobalTheory.ToricDenomBridge
