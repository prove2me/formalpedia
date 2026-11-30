-- Prove2me | Theorems.hex_3c.hex_31.Thm_GlobalTheory_CompanionTheory_LineChainProof_wt_cont
-- name    : GlobalTheory.CompanionTheory.LineChainProof.wt_cont
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T15:59:17.873398+00:00
-- url     : https://prove2.me/theorems/3c31b518-fffb-5e71-8d0d-c3a00a4ea4bf
-- title:
--   Line Chain Proof: wt cont
-- statement:
--   The Line Chain Proof construction uses the wt cont property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/IntegrableOfLtTop.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/IntegrableOfLtTop.lean#L19-L20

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

theorem GlobalTheory.CompanionTheory.LineChainProof.wt_cont {u : ℝ → ℂ} (R : ℝ) (hu : Continuous u) : Continuous (wt R u) := by sorry
