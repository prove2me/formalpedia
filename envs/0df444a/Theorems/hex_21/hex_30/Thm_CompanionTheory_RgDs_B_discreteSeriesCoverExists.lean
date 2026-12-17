-- Prove2me | Theorems.hex_21.hex_30.Thm_CompanionTheory_RgDs_B_discreteSeriesCoverExists
-- name    : CompanionTheory.RgDs.B.discreteSeriesCoverExists
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:50:08.741478+00:00
-- url     : https://prove2.me/theorems/2130cae6-11b9-51ac-831d-bf9337638071
-- title:
--   B: discrete Series Cover Exists
-- statement:
--   The B construction uses the discrete Series Cover Exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/KTypesAbove.lean#L19-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/KTypesAbove.lean#L19-L19

import Definitions.hex_48.hex_da.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_CoverExistsOf
import Definitions.hex_70.hex_36.Def_CompanionTheory_RealGroups_FormalDegrees_ArchimedeanFormalDegrees_ExplicitFunctionSquareIntegrable
import Definitions.hex_cc.hex_a5.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_EquivariantSections_KeyIdentityHolds
import Definitions.hex_a0.hex_93.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_HilbertSpaceModels_HilbertSpaceRealisationHolds
import Definitions.hex_fc.hex_c1.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_InfinitesimalCharacters_DiscreteSeriesInfinitesimalCharacter
import Definitions.hex_cd.hex_82.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_KTypesAbove
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.RgDs CompanionTheory.RgDs.B

theorem CompanionTheory.RgDs.B.discreteSeriesCoverExists : GlobalTheory.Published.DiscreteSeriesCoverExists := by sorry
