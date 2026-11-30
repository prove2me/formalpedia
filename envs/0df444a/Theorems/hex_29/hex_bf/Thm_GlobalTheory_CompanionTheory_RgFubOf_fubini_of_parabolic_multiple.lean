-- Prove2me | Theorems.hex_29.hex_bf.Thm_GlobalTheory_CompanionTheory_RgFubOf_fubini_of_parabolic_multiple
-- name    : GlobalTheory.CompanionTheory.RgFubOf.fubini_of_parabolic_multiple
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T16:02:05.550256+00:00
-- url     : https://prove2.me/theorems/29bf3edf-2b82-5d2a-ab1d-937c13fd3d4d
-- title:
--   Rg Fub Of: fubini of parabolic multiple
-- statement:
--   The Rg Fub Of construction uses the fubini of parabolic multiple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/FubiniOfParabolicHaarMultiple.lean#L13-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/FubiniOfParabolicHaarMultiple.lean#L13-L36

import Mathlib
import Definitions.hex_2c.hex_76.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_LineFormulas_Fub2
import Definitions.hex_b7.hex_17.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_FubiniOfParabolicHaarMultiple
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgFubOf
open CompanionTheory.RgExh.Dec CompanionTheory.RgExh.Dec.N.S

theorem GlobalTheory.CompanionTheory.RgFubOf.fubini_of_parabolic_multiple : CompanionTheory.RgExh.Dec.N.S.Fub2 → CompanionTheory.RgExh.Dec.N.S.Fub := by sorry
