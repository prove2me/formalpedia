-- Prove2me | Theorems.hex_35.hex_e6.Thm_Formalism_MainNotions_LemmaBAlt_components_in_filtration_contraction_single
-- name    : Formalism.MainNotions.LemmaBAlt.components_in_filtration_contraction_single
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:15:12.220023+00:00
-- url     : https://prove2.me/theorems/35e65947-9612-5c3c-bd49-81fbd142026d
-- title:
--   Lemma BAlt: components in filtration contraction single
-- statement:
--   The Lemma BAlt construction uses the components in filtration contraction single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L832-L837
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L832-L837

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
open Formalism.MainNotions.G.GLWeightTheory
variable {n : ℕ} {Q : Type*} [CommRing Q] (Fl : flt_Fil Q)

theorem Formalism.MainNotions.LemmaBAlt.components_in_filtration_contraction_single {s : ℤ} {K : Finset (Fin n) → Q} (h : ComponentsInFiltration Fl s K) (m : Fin n) : ComponentsInFiltration Fl s (exteriorContraction Q m K) := by sorry
