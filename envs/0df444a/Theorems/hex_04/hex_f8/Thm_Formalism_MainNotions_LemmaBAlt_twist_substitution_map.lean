-- Prove2me | Theorems.hex_04.hex_f8.Thm_Formalism_MainNotions_LemmaBAlt_twist_substitution_map
-- name    : Formalism.MainNotions.LemmaBAlt.twist_substitution_map
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:23:12.059742+00:00
-- url     : https://prove2.me/theorems/04f8409a-b8be-545b-ba5c-253a8bd8e587
-- title:
--   Lemma BAlt: twist substitution map
-- statement:
--   The Lemma BAlt construction uses the twist substitution map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L129-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L129-L132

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

theorem Formalism.MainNotions.LemmaBAlt.twist_substitution_map {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R') {ι : Type*} {n : ℕ}
    (LL : Letters ι) (S : Set ι) (j : Fin n) (G : MvPolynomial (ι × Fin n) R) :
    twistSub LL S j (MvPolynomial.map φ G) = MvPolynomial.map (laurentBaseChange φ n) (twistSub LL S j G) := by sorry
