-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.MeasOff.mInt_eq_of_dens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:50:46.718695+00:00
-- url     : https://prove2.me/submissions/00ded20b-5a32-4d33-8c65-290928aa50a5

import Mathlib
import Definitions.hex_fb.hex_a6.Def_ReciprocityTheory_AnalyticForms_LeviForms_ConvExpandStatement
import Definitions.hex_b1.hex_56.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocDensAddOfFunContinuousOn
import Definitions.hex_05.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedDensityNonnegOffNullSet
import Theorems.hex_47.hex_f6.Thm_GlobalTheory_CompanionTheory_Ar_Giv_MeasOff_isOpen_ov
import Theorems.hex_e4.hex_ca.Thm_GlobalTheory_CompanionTheory_Ar_Giv_MeasOff_measurable_indicator
import Theorems.hex_a2.hex_3e.Thm_GlobalTheory_CompanionTheory_Ar_Giv_MeasOff_restrict_target_eq
import Theorems.hex_64.hex_f9.Thm_GlobalTheory_CompanionTheory_Ar_Giv_MeasOff_chart_integrable_integral
import Theorems.hex_e8.hex_de.Thm_GlobalTheory_CompanionTheory_Ar_Giv_MeasOff_chart_ae_mem
import Theorems.hex_78.hex_69.Thm_GlobalTheory_CompanionTheory_Ar_Giv_MeasOff_integrableOn_ov
import Theorems.hex_0d.hex_02.Thm_ReciprocityTheory_AnForm_M_existsPartition
import Theorems.hex_7c.hex_af.Thm_ReciprocityTheory_AnForm_M_mInt_eq_integralWith
import Theorems.hex_21.hex_25.Thm_ReciprocityTheory_AnForm_M_maMeasure_eq_sum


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
variable [CompactSpace X] [T2Space X]
namespace GlobalTheory.CompanionTheory.Ar.Giv.MeasOff
theorem _root_.solution (A : FinHolAtlas e X) {U : Set X} (Φ : Fin e → LocPot X) (hU : IsOpen U)
    (hnull : ∀ j, volume ((A.chart j).target ∩ (A.chart j).symm ⁻¹' Uᶜ) = 0)
    (hcont : ∀ j, ContinuousOn (locDens A Φ j) (ov A U j))
    (hnn : ∀ j, ∀ y ∈ ov A U j, 0 ≤ locDens A Φ j y)
    (hch : ∀ j k, ∀ y ∈ ov A U j, (A.chart j).symm y ∈ (A.chart k).source →
      locDens A Φ j y = locDens A Φ k (A.chart k ((A.chart j).symm y)) *
        Complex.normSq (ReciprocityTheory.AnForm.A.jacC (A.chart k ∘ (A.chart j).symm) y).det)
    {g : X → ℝ} (hgc : ContinuousOn g U) (hgi : Integrable g (maMeasure A Φ)) :
    MIntegrable A Φ g ∧ mInt A Φ g = ∫ y, g y ∂maMeasure A Φ := by
  have hne : Nonempty (ChartPartition A) := existsPartition A
  set P := hne.some with hPd
  have hG := measurable_indicator hU hgc
  rw [maMeasure_eq_sum A Φ hne] at hgi ⊢
  have hgk : ∀ k, Integrable g (chartMeasure A P Φ k) := fun k =>
    integrable_finsetSum_measure.mp hgi k (Finset.mem_univ k)
  have hae : ∀ k, U.indicator g =ᵐ[chartMeasure A P Φ k] g := fun k =>
    (chart_ae_mem A P Φ hU hnull k).mono fun x hx => Set.indicator_of_mem hx g
  have hfacts := fun k => chart_integrable_integral A P Φ hU hnull hcont hnn k hG
  have hI := fun k => (hfacts k).1.mp ((hgk k).congr (hae k).symm)
  refine ⟨fun j K hK hKc => ?_, ?_⟩
  · have h1 := integrableOn_ov A P Φ hU hcont hnn hch hG hI j
    have h2 : IntegrableOn (fun y => U.indicator g ((A.chart j).symm y) * locDens A Φ j y)
        (A.chart j).target := by
      unfold IntegrableOn
      rw [restrict_target_eq A hnull j]
      exact h1
    have hev : ∀ᵐ y ∂(volume.restrict (A.chart j).target),
        U.indicator g ((A.chart j).symm y) * locDens A Φ j y =
          g ((A.chart j).symm y) * locDens A Φ j y := by
      rw [restrict_target_eq A hnull j]
      refine ae_restrict_of_forall_mem (isOpen_ov A hU j).measurableSet fun y hy => ?_
      rw [Set.indicator_of_mem (show (A.chart j).symm y ∈ U from hy.2)]
    exact (h2.mono_set hK).congr (ae_restrict_of_ae_restrict_of_subset hK hev)
  · rw [mInt_eq_integralWith A Φ hne, integral_finsetSum_measure fun k _ => hgk k]
    unfold integralWith
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← integral_congr_ae (hae k), (hfacts k).2, restrict_target_eq A hnull k]
    refine setIntegral_congr_fun (isOpen_ov A hU k).measurableSet fun y hy => ?_
    rw [Set.indicator_of_mem (show (A.chart k).symm y ∈ U from hy.2)]
    ring
end GlobalTheory.CompanionTheory.Ar.Giv.MeasOff
