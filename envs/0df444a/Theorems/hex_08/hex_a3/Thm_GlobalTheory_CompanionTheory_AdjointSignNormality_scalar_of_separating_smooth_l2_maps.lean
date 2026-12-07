-- Prove2me | Theorems.hex_08.hex_a3.Thm_GlobalTheory_CompanionTheory_AdjointSignNormality_scalar_of_separating_smooth_l2_maps
-- name    : GlobalTheory.CompanionTheory.AdjointSignNormality.scalar_of_separating_smooth_l2_maps
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:12:14.790011+00:00
-- url     : https://prove2.me/theorems/08a31559-ccec-5f23-8b83-e4dff4e7cdad
-- title:
--   Adjoint Sign Normality: scalar of separating smooth l2 maps
-- statement:
--   The Adjoint Sign Normality construction uses the scalar of separating smooth l2 maps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ScalarOfSeparatingSmoothL2Maps.lean#L107-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ScalarOfSeparatingSmoothL2Maps.lean#L107-L134

import Mathlib
import Definitions.hex_9a.hex_b6.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_SimpleDistinctness_ScalarCharacterOfL2Embedding
import Definitions.hex_12.hex_3e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_AnyAdj
import Definitions.hex_ab.hex_f3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RregRep
import Definitions.hex_31.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRTWNeAlg
import Definitions.hex_5a.hex_a8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreKLExistsOfAlg
import Definitions.hex_33.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFiniteIdem
import Definitions.hex_25.hex_11.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ScalarOfSeparatingSmoothL2Maps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdjointSignNormality
open CompanionTheory.RgExh CompanionTheory.RgExh.Fin ReciprocityTheory.ChartRestriction.DS
open Formalism.REAL (GlRel qdet)
variable {n : ℕ} {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]

theorem GlobalTheory.CompanionTheory.AdjointSignNormality.scalar_of_separating_smooth_l2_maps : ScalarCharacterOfL2Embedding := by sorry
