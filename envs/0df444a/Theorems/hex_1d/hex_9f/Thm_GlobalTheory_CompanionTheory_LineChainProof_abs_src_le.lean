-- Prove2me | Theorems.hex_1d.hex_9f.Thm_GlobalTheory_CompanionTheory_LineChainProof_abs_src_le
-- name    : GlobalTheory.CompanionTheory.LineChainProof.abs_src_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:59:30.857927+00:00
-- url     : https://prove2.me/theorems/1d9fbb5e-4b9f-5b40-aadf-9e345807f842
-- title:
--   Line Chain Proof: abs src le
-- statement:
--   The Line Chain Proof construction uses the abs src le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/IntegrableOfLtTop.lean#L50-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/IntegrableOfLtTop.lean#L50-L67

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

theorem GlobalTheory.CompanionTheory.LineChainProof.abs_src_le (R : ℝ) (u g : ℝ → ℂ) (t : ℝ) {c : ℝ} (hc : 0 < c) :
    |src R u g t| ≤ c * wt R u t + wt R g t / c := by sorry
