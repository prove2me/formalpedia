-- Prove2me | Theorems.hex_36.hex_6b.Thm_GlobalTheory_CompanionTheory_SlabLemma_wt_ne_zero
-- name    : GlobalTheory.CompanionTheory.SlabLemma.wt_ne_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-30T16:00:02.496826+00:00
-- url     : https://prove2.me/theorems/366b126a-e292-5c3f-baa3-0ce3fe840121
-- title:
--   Slab Lemma: wt ne zero
-- statement:
--   The Slab Lemma construction uses the wt ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/SlabStatement.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/SlabStatement.lean#L18-L20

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

theorem GlobalTheory.CompanionTheory.SlabLemma.wt_ne_zero (c t : ℝ) : wt c t ≠ 0 := by sorry
