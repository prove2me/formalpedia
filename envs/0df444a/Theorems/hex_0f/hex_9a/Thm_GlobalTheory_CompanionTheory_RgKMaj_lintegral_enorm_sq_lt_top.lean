-- Prove2me | Theorems.hex_0f.hex_9a.Thm_GlobalTheory_CompanionTheory_RgKMaj_lintegral_enorm_sq_lt_top
-- name    : GlobalTheory.CompanionTheory.RgKMaj.lintegral_enorm_sq_lt_top
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T15:59:58.937656+00:00
-- url     : https://prove2.me/theorems/0f9a58b2-d4eb-5c10-9c50-b5bf1c79cde6
-- title:
--   Rg KMaj: lintegral enorm sq lt top
-- statement:
--   The Rg KMaj construction uses the lintegral enorm sq lt top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/MaximalCompactStatement.lean#L44-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/MaximalCompactStatement.lean#L44-L50

import Mathlib
import Definitions.hex_6a.hex_15.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_LineFormulas_LineFacts
import Definitions.hex_b5.hex_90.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_MaximalCompactStatement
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
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgKMaj

theorem GlobalTheory.CompanionTheory.RgKMaj.lintegral_enorm_sq_lt_top {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℂ}
    (h : MemLp f 2 μ) : (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) < ⊤ := by sorry
