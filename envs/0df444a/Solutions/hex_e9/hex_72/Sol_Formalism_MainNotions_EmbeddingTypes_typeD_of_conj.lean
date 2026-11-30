-- Prove2me | solution 1 for Formalism.MainNotions.EmbeddingTypes.typeD_of_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:46:13.219052+00:00
-- url     : https://prove2.me/submissions/91feab8e-16cc-4d20-a572-197ba2672828

import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_b5.hex_0a.Def_Formalism_WachLatticeTwists_TheoremNFiveSplit
import Definitions.hex_cd.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpAndLengthOfAdmitted
import Theorems.hex_98.hex_fa.Thm_Formalism_MainNotions_EmbeddingTypes_not_typeU_conj
import Theorems.hex_18.hex_34.Thm_Formalism_MainNotions_EmbeddingTypes_induces_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.WeaklyAdmissibleFiltrations Module Formalism.MainNotions.N
open Formalism Formalism.MainNotions Formalism.MainNotions.EmbeddingTypes
open NumberField IsDedekindDomain
variable {E Lc Kf : Type} [Field E] [NumberField E] [Field Lc] [Field Kf]
namespace Formalism.MainNotions.EmbeddingTypes
theorem _root_.solution (sm : Set Kf) (cj : E ≃ₐ[ℚ] E) (b : E) (z : ℂ) (hz : z ≠ 0)
    (hzi : starRingEnd ℂ z = -z)
    (hcj : ∀ (φ : E →+* ℂ) (x : E), φ (cj x) = starRingEnd ℂ (φ x))
    (embK : Lc →+* Kf) (embC : Lc →+* ℂ) (u w : HeightOneSpectrum (𝓞 E))
    (h : ∀ x y : 𝓞 E, (y : E) = cj (x : E) → (x ∈ u.asIdeal ↔ y ∈ w.asIdeal))
    (hU : ∀ σ : E →+* Kf, Induces sm u σ → TypeUAt b z embK embC σ)
    (σ : E →+* Kf) (hσ : Induces sm w σ) : ¬ TypeUAt b z embK embC σ := by
  intro hT
  have hI := induces_conj sm cj u w h σ hσ
  obtain ⟨_, hT2⟩ := hU _ hI
  exact not_typeU_conj (cj : E →+* E) b z hz hzi hcj embK embC σ hT hT2
end Formalism.MainNotions.EmbeddingTypes
