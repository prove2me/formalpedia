-- Prove2me | Theorems.hex_05.hex_4d.Thm_GlobalTheory_CompanionTheory_SlabLemma_measurable_line
-- name    : GlobalTheory.CompanionTheory.SlabLemma.measurable_line
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T16:00:02.318161+00:00
-- url     : https://prove2.me/theorems/054dff4c-3657-5779-bdce-0c093e819a18
-- title:
--   Slab Lemma: measurable line
-- statement:
--   The Slab Lemma construction uses the measurable line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/SlabStatement.lean#L42-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/SlabStatement.lean#L42-L47

import Mathlib
import Definitions.hex_6a.hex_15.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_LineFormulas_LineFacts
import Definitions.hex_7f.hex_32.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_SlabStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SlabLemma
variable {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]

theorem GlobalTheory.CompanionTheory.SlabLemma.measurable_line {F : G → ℝ≥0∞} {a : ℝ → G} (c : ℝ) (hF : Measurable F) (ha : Measurable a) :
    Measurable (line F a c) := by sorry
