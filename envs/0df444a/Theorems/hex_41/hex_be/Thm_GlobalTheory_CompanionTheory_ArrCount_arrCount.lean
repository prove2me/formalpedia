-- Prove2me | Theorems.hex_41.hex_be.Thm_GlobalTheory_CompanionTheory_ArrCount_arrCount
-- name    : GlobalTheory.CompanionTheory.ArrCount.arrCount
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T16:40:31.746332+00:00
-- url     : https://prove2.me/theorems/41be3b5a-4801-59f7-b836-ee38eace65b9
-- title:
--   Arr Count: arr Count
-- statement:
--   The Arr Count construction uses the arr Count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ExistsUniqueParam.lean#L40-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/ExistsUniqueParam.lean#L40-L66

import Mathlib
import Definitions.hex_9a.hex_b6.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_SimpleDistinctness_ScalarCharacterOfL2Embedding
import Definitions.hex_16.hex_b6.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExistsUniqueParam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ArrCount

theorem GlobalTheory.CompanionTheory.ArrCount.arrCount : CompanionTheory.RgExh.Fin.ArrCount := by sorry
