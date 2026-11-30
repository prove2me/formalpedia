-- Prove2me | Theorems.hex_36.hex_59.Thm_GlobalTheory_CompanionTheory_LineChainProof_enn_wt
-- name    : GlobalTheory.CompanionTheory.LineChainProof.enn_wt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-30T15:59:31.906316+00:00
-- url     : https://prove2.me/theorems/3659abb1-62e3-59b5-88b8-e1a3d1de80fa
-- title:
--   Line Chain Proof: enn wt
-- statement:
--   The Line Chain Proof construction uses the enn wt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/IntegrableOfLtTop.lean#L348-L351
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/IntegrableOfLtTop.lean#L348-L351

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

theorem GlobalTheory.CompanionTheory.LineChainProof.enn_wt (S : ℝ) (u : ℝ → ℂ) (t : ℝ) :
    ‖u t‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (2 * S * t)) = ENNReal.ofReal (wt S u t) := by sorry
