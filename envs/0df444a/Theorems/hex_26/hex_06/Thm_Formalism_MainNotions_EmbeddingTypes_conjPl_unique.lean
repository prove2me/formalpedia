-- Prove2me | Theorems.hex_26.hex_06.Thm_Formalism_MainNotions_EmbeddingTypes_conjPl_unique
-- name    : Formalism.MainNotions.EmbeddingTypes.conjPl_unique
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T20:50:02.340034+00:00
-- url     : https://prove2.me/theorems/2606a0b9-ce10-4c33-abbb-465c9516d265
-- title:
--   Embedding Types: conj Pl unique
-- statement:
--   The Embedding Types construction uses the conj Pl unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpAndLengthOfAdmitted.lean#L393-L401
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpAndLengthOfAdmitted.lean#L393-L401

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

theorem Formalism.MainNotions.EmbeddingTypes.conjPl_unique {E : Type} [Field E] [NumberField E] (cj : E ≃ₐ[ℚ] E)
    (u v v' : HeightOneSpectrum (𝓞 E))
    (h : ∀ x y : 𝓞 E, (y : E) = cj (x : E) → (x ∈ u.asIdeal ↔ y ∈ v.asIdeal))
    (h' : ∀ x y : 𝓞 E, (y : E) = cj (x : E) → (x ∈ u.asIdeal ↔ y ∈ v'.asIdeal)) : v = v' := by sorry
