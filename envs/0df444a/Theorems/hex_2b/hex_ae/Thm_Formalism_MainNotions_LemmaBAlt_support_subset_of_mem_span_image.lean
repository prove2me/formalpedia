-- Prove2me | Theorems.hex_2b.hex_ae.Thm_Formalism_MainNotions_LemmaBAlt_support_subset_of_mem_span_image
-- name    : Formalism.MainNotions.LemmaBAlt.support_subset_of_mem_span_image
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:55:54.647321+00:00
-- url     : https://prove2.me/theorems/2baec72e-2013-4433-a64a-349f3609f4ad
-- title:
--   Lemma BAlt: support subset of mem span image
-- statement:
--   The Lemma BAlt construction uses the support subset of mem span image property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L233-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L233-L239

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

theorem Formalism.MainNotions.LemmaBAlt.support_subset_of_mem_span_image {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M] {v : ι → M}
    (hv : LinearIndependent R v) (l : ι →₀ R) (s : Set ι)
    (h : Finsupp.linearCombination R v l ∈ Submodule.span R (v '' s)) : (l.support : Set ι) ⊆ s := by sorry
