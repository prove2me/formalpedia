-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.MeasOff.chart_ae_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:29:23.653789+00:00
-- url     : https://prove2.me/submissions/7c96c284-9d37-446a-bb8d-e6f1ad7246a4

import Mathlib
import Definitions.hex_fb.hex_a6.Def_ReciprocityTheory_AnalyticForms_LeviForms_ConvExpandStatement
import Definitions.hex_b1.hex_56.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocDensAddOfFunContinuousOn
import Definitions.hex_05.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedDensityNonnegOffNullSet
import Theorems.hex_47.hex_f6.Thm_GlobalTheory_CompanionTheory_Ar_Giv_MeasOff_isOpen_ov
import Theorems.hex_a2.hex_3e.Thm_GlobalTheory_CompanionTheory_Ar_Giv_MeasOff_restrict_target_eq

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
open GlobalTheory.CompanionTheory.Ar.Giv.MeasOff
variable {e : ℕ} {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
namespace GlobalTheory.CompanionTheory.Ar.Giv.MeasOff
theorem _root_.solution (A : FinHolAtlas e X) (P : ChartPartition A) {U : Set X}
    (Φ : Fin e → LocPot X) (hU : IsOpen U)
    (hnull : ∀ j, volume ((A.chart j).target ∩ (A.chart j).symm ⁻¹' Uᶜ) = 0) (k : Fin A.n) :
    ∀ᵐ x ∂chartMeasure A P Φ k, x ∈ U := by
  unfold chartMeasure
  rw [restrict_target_eq A hnull k]
  have hVm := (isOpen_ov A hU k).measurableSet
  have hsm : AEMeasurable (A.chart k).symm (volume.restrict (ov A U k)) :=
    ((A.chart k).continuousOn_symm.mono Set.inter_subset_left).aemeasurable hVm
  have hac := withDensity_absolutelyContinuous (volume.restrict (ov A U k)) (fun y =>
    ENNReal.ofReal (P.χ k ((A.chart k).symm y) * locDens A Φ k y))
  refine (ae_map_iff (hsm.mono_ac hac) (p := fun x => x ∈ U) hU.measurableSet).2 ?_
  exact hac.ae_le (ae_restrict_of_forall_mem hVm fun y hy => hy.2)
end GlobalTheory.CompanionTheory.Ar.Giv.MeasOff
