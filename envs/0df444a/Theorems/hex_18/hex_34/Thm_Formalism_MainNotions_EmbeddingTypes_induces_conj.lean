-- Prove2me | Theorems.hex_18.hex_34.Thm_Formalism_MainNotions_EmbeddingTypes_induces_conj
-- name    : Formalism.MainNotions.EmbeddingTypes.induces_conj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T20:19:35.884335+00:00
-- url     : https://prove2.me/theorems/18347cd7-033d-5922-b20d-1ae027df4539
-- title:
--   Embedding Types: induces conj
-- statement:
--   The Embedding Types construction uses the induces conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpAndLengthOfAdmitted.lean#L445-L455
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpAndLengthOfAdmitted.lean#L445-L455

import Definitions.hex_16.hex_ec.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypes
import Definitions.hex_b5.hex_0a.Def_Formalism_WachLatticeTwists_TheoremNFiveSplit
import Definitions.hex_cd.hex_ed.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpAndLengthOfAdmitted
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

theorem Formalism.MainNotions.EmbeddingTypes.induces_conj (sm : Set Kf) (cj : E ≃ₐ[ℚ] E) (u w : HeightOneSpectrum (𝓞 E))
    (h : ∀ x y : 𝓞 E, (y : E) = cj (x : E) → (x ∈ u.asIdeal ↔ y ∈ w.asIdeal)) (σ : E →+* Kf)
    (hσ : Induces sm w σ) : Induces sm u (σ.comp (cj : E →+* E)) := by sorry
