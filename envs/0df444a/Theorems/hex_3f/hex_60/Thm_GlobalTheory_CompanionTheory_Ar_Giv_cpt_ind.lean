-- Prove2me | Theorems.hex_3f.hex_60.Thm_GlobalTheory_CompanionTheory_Ar_Giv_cpt_ind
-- name    : GlobalTheory.CompanionTheory.Ar.Giv.cpt_ind
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:05:05.08318+00:00
-- url     : https://prove2.me/theorems/3f60fbc2-4505-5615-8ac1-aeb24fdaf38b
-- title:
--   Giv: cpt ind
-- statement:
--   The Giv construction uses the cpt ind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/CompactPartIntegralsTendsto.lean#L209-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/CompactPartIntegralsTendsto.lean#L209-L227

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

theorem GlobalTheory.CompanionTheory.Ar.Giv.cpt_ind [CompactSpace X] [T2Space X] (A : FinHolAtlas e X)
    (hne : Nonempty (ChartPartition A)) (Φ : Fin e → LocPot X) {K U S : Set X} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U)
    (hc : ∀ j, ContinuousOn (locDens A Φ j) ((A.chart j).target ∩ (A.chart j).symm ⁻¹' U))
    (hS : MeasurableSet S) (hSK : S ⊆ K) {f : X → ℝ} (hf : ContinuousOn f U) :
    Integrable (S.indicator f) (maMeasure A Φ) ∧ ∫ x in S, f x ∂maMeasure A Φ =
      ∑ j, ∫ y in cptSet A hne.some K j,
        S.indicator f ((A.chart j).symm y) * max (cptW A hne.some Φ j y) 0 := by sorry
