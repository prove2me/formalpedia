-- Prove2me | Theorems.hex_10.hex_ec.Thm_GlobalTheory_FoldLe_tsum_lintegral_le
-- name    : GlobalTheory.FoldLe.tsum_lintegral_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:57:07.619403+00:00
-- url     : https://prove2.me/theorems/10ecb640-3fe8-4ac5-8e0b-c7b5c557f25e
-- title:
--   Fold Le: tsum lintegral le
-- statement:
--   The Fold Le construction uses the tsum lintegral le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnfoldingFundamentalDomainIntegral.lean#L8-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnfoldingFundamentalDomainIntegral.lean#L8-L19

import Mathlib
import Definitions.hex_eb.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingFundamentalDomainIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory
open scoped Pointwise
open GlobalTheory GlobalTheory.FoldLe

theorem GlobalTheory.FoldLe.tsum_lintegral_le {α ι : Type} [MeasurableSpace α] (μ : Measure α) (f : ι → α → ℝ≥0∞) :
    ∑' i, ∫⁻ x, f i x ∂μ ≤ ∫⁻ x, ∑' i, f i x ∂μ := by sorry
