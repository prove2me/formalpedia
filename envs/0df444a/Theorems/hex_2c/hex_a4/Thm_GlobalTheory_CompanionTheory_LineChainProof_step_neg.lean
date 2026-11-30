-- Prove2me | Theorems.hex_2c.hex_a4.Thm_GlobalTheory_CompanionTheory_LineChainProof_step_neg
-- name    : GlobalTheory.CompanionTheory.LineChainProof.step_neg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T15:59:10.611401+00:00
-- url     : https://prove2.me/theorems/2ca47ce0-f7f6-5330-a669-edb93367af7f
-- title:
--   Line Chain Proof: step neg
-- statement:
--   The Line Chain Proof construction uses the step neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/IntegrableOfLtTop.lean#L185-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/IntegrableOfLtTop.lean#L185-L202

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

theorem GlobalTheory.CompanionTheory.LineChainProof.step_neg {b : ℝ} (hae : z.re + R = -b) (hb : 0 < b) (hu : Continuous u) (hg : Continuous g)
    (hd : ∀ t, 0 ≤ t → HasDerivAt u (z * u t + g t) t)
    (iu : IntegrableOn (wt R u) (Ioi 0)) {P : ℝ}
    (hP : ∀ T, 0 ≤ T → ∫ t in (0 : ℝ)..T, wt R g t ≤ P) :
    b * ∫ t in Ioi (0 : ℝ), wt R u t ≤ wt R u 0 + P / b := by sorry
