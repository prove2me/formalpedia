-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.cpt_aesm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:33:40.134472+00:00
-- url     : https://prove2.me/submissions/a3101212-66de-41b9-b017-88fdf932b65b

import Mathlib
import Definitions.hex_fb.hex_a6.Def_ReciprocityTheory_AnalyticForms_LeviForms_ConvExpandStatement
import Definitions.hex_43.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CompactPartIntegralsTendsto
import Theorems.hex_38.hex_85.Thm_GlobalTheory_CompanionTheory_Ar_Giv_cptSet_subset_target
import Theorems.hex_29.hex_f0.Thm_GlobalTheory_CompanionTheory_Ar_Giv_cptSet_compact
import Theorems.hex_ae.hex_3b.Thm_GlobalTheory_CompanionTheory_Ar_Giv_cptW_continuousOn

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
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution [CompactSpace X] (A : FinHolAtlas e X) (P : ChartPartition A)
    (Φ : Fin e → LocPot X) {K U : Set X} (hK : IsClosed K) (hKU : K ⊆ U) (j : Fin A.n)
    (hc : ContinuousOn (locDens A Φ j) ((A.chart j).target ∩ (A.chart j).symm ⁻¹' U))
    {G : X → ℝ} (hG : Measurable G) :
    AEStronglyMeasurable (fun y => G ((A.chart j).symm y) * max (cptW A P Φ j y) 0)
      (volume.restrict (cptSet A P K j)) := by
  have hCm : MeasurableSet (cptSet A P K j) := (cptSet_compact A P hK j).isClosed.measurableSet
  have hs : ContinuousOn (A.chart j).symm (cptSet A P K j) :=
    (A.chart j).continuousOn_symm.mono (cptSet_subset_target A P K j)
  have h1 : AEMeasurable (fun y => G ((A.chart j).symm y)) (volume.restrict (cptSet A P K j)) :=
    hG.comp_aemeasurable (hs.aemeasurable hCm)
  have h2 : AEMeasurable (fun y => max (cptW A P Φ j y) 0) (volume.restrict (cptSet A P K j)) :=
    ((cptW_continuousOn A P Φ hKU j hc).aemeasurable hCm).max aemeasurable_const
  exact (h1.mul h2).aestronglyMeasurable
end GlobalTheory.CompanionTheory.Ar.Giv
