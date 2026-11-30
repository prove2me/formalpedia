-- Prove2me | Theorems.hex_27.hex_af.Thm_Formalism_MainNotions_LemmaBAlt_map_linear_combination_words
-- name    : Formalism.MainNotions.LemmaBAlt.map_linear_combination_words
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:16:37.75981+00:00
-- url     : https://prove2.me/theorems/27afb620-8f2a-5702-9867-8b0ca0a1d929
-- title:
--   Lemma BAlt: map linear combination words
-- statement:
--   The Lemma BAlt construction uses the map linear combination words property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L343-L351
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L343-L351

import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {N n : ℕ} (LL : Letters (Fin N)) (B : Fin N → ℕ)

theorem Formalism.MainNotions.LemmaBAlt.map_linear_combination_words {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R') (l : StandardWordIndex n LL B →₀ R) :
    MvPolynomial.map φ (Finsupp.linearCombination R (columnWord LL B R) l) =
      Finsupp.linearCombination R' (columnWord LL B R') (l.mapRange φ (map_zero φ)) := by sorry
