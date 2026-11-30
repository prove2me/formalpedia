-- Prove2me | Theorems.hex_13.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionImageSup_lintegral_chart_le_2ed93b7027ce
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionImageSup_lintegral_chart_le_2ed93b7027ce
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T04:24:46.551564+00:00
-- url     : https://prove2.me/theorems/13e940fd-5eb2-5379-b9f8-2501b986a941
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Image Sup lintegral chart le 2ed93b7027ce: P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Image Sup lintegral chart le 2ed9
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Image Sup lintegral chart le 2ed93b7027ce construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Resolution Image Sup lintegral chart le 2ed93b7027ce property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResolutionImageSup.lean#L72-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResolutionImageSup.lean#L72-L105

import Mathlib
import Definitions.hex_c5.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResolutionImageSup
import Definitions.hex_e4.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsChartSup
import Definitions.hex_30.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResolutionSupBound
import Definitions.hex_65.hex_71.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResolutionImageSup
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.ResolutionImageSup
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionImageSup_lintegral_chart_le_2ed93b7027ce {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] {e : ℕ}
    (φ : OpenPartialHomeomorph X (Fin e → ℂ)) (μ : Measure X) {ν : (Fin e → ℂ) → ℝ}
    (hν : ContinuousOn ν φ.target)
    (hμ : ∀ S : Set X, MeasurableSet S → S ⊆ φ.source →
      μ S = ∫⁻ y in φ.target ∩ φ.symm ⁻¹' S, ENNReal.ofReal (ν y))
    {g : X → ENNReal} (hg : Measurable g) :
    ∫⁻ z in φ.target, ENNReal.ofReal (ν z) * g (φ.symm z) ≤ ∫⁻ y, g y ∂μ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ResolutionImageSup».«lintegral_chart_le» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResolutionImageSup_lintegral_chart_le_2ed93b7027ce
