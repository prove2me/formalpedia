-- Prove2me | Theorems.hex_3a.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionImageSup_lintegral_chart_le_86f4b22aeef4
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionImageSup_lintegral_chart_le_86f4b22aeef4
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:17:42.076723+00:00
-- url     : https://prove2.me/theorems/3a0eda7e-6cb0-5887-aac7-54485e8a72d5
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Block Resolution Image Sup lintegral chart le 86f4b22aeef4: P2 M Ground Theory Heights  Heights Hilbert Samuel Block Resolution Image Sup lintegral c
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Block Resolution Image Sup lintegral chart le 86f4b22aeef4 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Block Resolution Image Sup lintegral chart le 86f4b22aeef4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockResolutionImageSup.lean#L29-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PBlockResolutionImageSup.lean#L29-L62

import Mathlib
import Definitions.hex_bd.hex_f4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockResolutionImageSup
import Definitions.hex_e4.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartSup
import Definitions.hex_1c.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockResolutionImageSup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory Set Filter Topology
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockResolutionImageSup

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionImageSup_lintegral_chart_le_86f4b22aeef4 {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] {e : ℕ}
    (φ : OpenPartialHomeomorph X (Fin e → ℂ)) (μ : Measure X) {ν : (Fin e → ℂ) → ℝ}
    (hν : ContinuousOn ν φ.target)
    (hμ : ∀ S : Set X, MeasurableSet S → S ⊆ φ.source →
      μ S = ∫⁻ y in φ.target ∩ φ.symm ⁻¹' S, ENNReal.ofReal (ν y))
    {g : X → ENNReal} (hg : Measurable g) :
    ∫⁻ z in φ.target, ENNReal.ofReal (ν z) * g (φ.symm z) ≤ ∫⁻ y, g y ∂μ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«BlockResolutionImageSup».«lintegral_chart_le» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockResolutionImageSup_lintegral_chart_le_86f4b22aeef4
