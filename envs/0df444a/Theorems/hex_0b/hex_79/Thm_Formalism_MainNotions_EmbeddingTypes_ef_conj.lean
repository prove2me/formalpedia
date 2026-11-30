-- Prove2me | Theorems.hex_0b.hex_79.Thm_Formalism_MainNotions_EmbeddingTypes_ef_conj
-- name    : Formalism.MainNotions.EmbeddingTypes.ef_conj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T21:53:33.728829+00:00
-- url     : https://prove2.me/theorems/0b79efbc-eb34-46a0-9dcc-9f0c3029cd33
-- title:
--   Embedding Types: ef conj
-- statement:
--   The Embedding Types construction uses the ef conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpAndLengthOfAdmitted.lean#L416-L429
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JumpAndLengthOfAdmitted.lean#L416-L429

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
open NumberField IsDedekindDomain Pointwise

theorem Formalism.MainNotions.EmbeddingTypes.ef_conj {E : Type} [Field E] [NumberField E] (cj : E ≃ₐ[ℚ] E)
    (u w : HeightOneSpectrum (𝓞 E))
    (h : ∀ x y : 𝓞 E, (y : E) = cj (x : E) → (x ∈ u.asIdeal ↔ y ∈ w.asIdeal)) :
    w.asIdeal.ramificationIdx ℤ * w.asIdeal.inertiaDeg ℤ =
      u.asIdeal.ramificationIdx ℤ * u.asIdeal.inertiaDeg ℤ := by sorry
