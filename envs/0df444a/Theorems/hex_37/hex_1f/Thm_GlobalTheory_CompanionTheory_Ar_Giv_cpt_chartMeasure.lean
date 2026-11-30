-- Prove2me | Theorems.hex_37.hex_1f.Thm_GlobalTheory_CompanionTheory_Ar_Giv_cpt_chartMeasure
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.cpt_chartMeasure
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:05:05.183445+00:00
-- url     : https://prove2.me/theorems/371f0f3b-fa8a-5aa3-8bae-9375ae3bba6b
-- title:
--   Giv: cpt chart Measure
-- statement:
--   The Giv construction uses the cpt chart Measure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/CompactPartIntegralsTendsto.lean#L105-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/CompactPartIntegralsTendsto.lean#L105-L135

import Mathlib
import Definitions.hex_fb.hex_a6.Def_ReciprocityTheory_AnalyticForms_LeviForms_ConvExpandStatement
import Definitions.hex_43.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CompactPartIntegralsTendsto
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.M.FinHolAtlas
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
noncomputable section
open scoped ENNReal
variable {e : ℕ} {X : Type} [TopologicalSpace X]
variable [MeasurableSpace X] [BorelSpace X]

theorem GlobalTheory.CompanionTheory.Ar.Giv.cpt_chartMeasure [CompactSpace X] (A : FinHolAtlas e X) (P : ChartPartition A)
    (Φ : Fin e → LocPot X) {K U : Set X} (hK : IsClosed K) (hKU : K ⊆ U) (j : Fin A.n)
    (hc : ContinuousOn (locDens A Φ j) ((A.chart j).target ∩ (A.chart j).symm ⁻¹' U))
    {G : X → ℝ} (hG : Measurable G) (hGK : ∀ x, x ∉ K → G x = 0) :
    (Integrable G (chartMeasure A P Φ j) ↔
      IntegrableOn (fun y => G ((A.chart j).symm y) * max (cptW A P Φ j y) 0) (cptSet A P K j)) ∧
    ∫ x, G x ∂chartMeasure A P Φ j =
      ∫ y in cptSet A P K j, G ((A.chart j).symm y) * max (cptW A P Φ j y) 0 := by sorry
