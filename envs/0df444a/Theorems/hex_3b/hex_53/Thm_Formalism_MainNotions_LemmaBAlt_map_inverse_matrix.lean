-- Prove2me | Theorems.hex_3b.hex_53.Thm_Formalism_MainNotions_LemmaBAlt_map_inverse_matrix
-- name    : Formalism.MainNotions.LemmaBAlt.map_inverse_matrix
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:16:29.982745+00:00
-- url     : https://prove2.me/theorems/3b53366f-e220-550a-aea1-0082a34f0aed
-- title:
--   Lemma BAlt: map inverse matrix
-- statement:
--   The Lemma BAlt construction uses the map inverse matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L108-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L108-L114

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
variable {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R') (n : ℕ)

theorem Formalism.MainNotions.LemmaBAlt.map_inverse_matrix : (gLinv R n).map (laurentBaseChange φ n) = gLinv R' n := by sorry
