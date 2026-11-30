-- Prove2me | Theorems.hex_1d.hex_83.Thm_GlobalTheory_CompanionTheory_LineChainProof_unit_le
-- name    : GlobalTheory.CompanionTheory.LineChainProof.unit_le
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T15:59:10.166259+00:00
-- url     : https://prove2.me/theorems/1d83f137-50de-5abb-aef6-12eec4ca2bba
-- title:
--   Line Chain Proof: unit le
-- statement:
--   The Line Chain Proof construction uses the unit le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/IntegrableOfLtTop.lean#L229-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/IntegrableOfLtTop.lean#L229-L247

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
variable {u g : ℝ → ℂ} {z : ℂ} {R a : ℝ}

theorem GlobalTheory.CompanionTheory.LineChainProof.unit_le (hu : Continuous u) :
    ∫ t in (0 : ℝ)..1, wt R u t ≤ Real.exp (2 * |R|) * ∫ t in Ioc (0 : ℝ) 1, ‖u t‖ ^ 2 := by sorry
