-- Prove2me | Theorems.hex_09.hex_4a.Thm_GlobalTheory_CompanionTheory_LineChainProof_integrable_of_lt_top
-- name    : GlobalTheory.CompanionTheory.LineChainProof.integrable_of_lt_top
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T15:59:10.527416+00:00
-- url     : https://prove2.me/theorems/094a749b-593b-5ad6-92d6-be3f5d8389ce
-- title:
--   Line Chain Proof: integrable of lt top
-- statement:
--   The Line Chain Proof construction uses the integrable of lt top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/IntegrableOfLtTop.lean#L353-L359
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/IntegrableOfLtTop.lean#L353-L359

import Mathlib
import Definitions.hex_1f.hex_5a.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_HilbertSchmidtDecay_HaarExists
import Definitions.hex_dc.hex_1e.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_IntegrableOfLtTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LineChainProof

theorem GlobalTheory.CompanionTheory.LineChainProof.integrable_of_lt_top {S : ℝ} {u : ℝ → ℂ} (hu : Continuous u)
    (h : ∫⁻ t in Ioi (0 : ℝ), ‖u t‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (2 * S * t)) < ⊤) :
    IntegrableOn (wt S u) (Ioi 0) := by sorry
