-- Prove2me | solution 1 for GlobalTheory.LogNormPullbackBound.maMeasure_zero_null
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T02:34:08.322868+00:00
-- url     : https://prove2.me/submissions/b98cae36-69e6-4829-9422-5dbdad350956

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_57.hex_38.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LogInt
import Definitions.hex_33.hex_3d.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasure
import Definitions.hex_86.hex_5c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_AnalyticSubsetChartLocal
import Definitions.hex_01.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableAbsLogNormSection
import Definitions.hex_86.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionPullbackHolomorphic
import Definitions.hex_a8.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncPullbackSectionBound
import Theorems.hex_13.hex_f1.Thm_GlobalTheory_LogNormPullbackBound_isAnalyticSubset_zero
import Theorems.hex_f0.hex_e2.Thm_GlobalTheory_LogNormPullbackBound_interior_zero_eq_empty
import Theorems.hex_31.hex_c3.Thm_GlobalTheory_AbsLogNormMeas_continuous_normSec
import Theorems.hex_70.hex_42.Thm_ReciprocityTheory_AnForm_M_analyticNull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt
open scoped ENNReal
open GlobalTheory GlobalTheory.LogNormPullbackBound
variable {d n : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
namespace GlobalTheory.LogNormPullbackBound
theorem _root_.solution (A : FinHolAtlas d X) (L : LocPot X) (s : X → X → ℂ)
    (hL : IsPotential A L) (hs : IsSection A L s) (B : FinHolAtlas n Y) (μ : Y → X)
    (hμ : HoloMap B A μ) {r : ℕ} (W : Fin r → Set Y) (m₀ : Fin r → ℕ)
    (hsnc : IsSNC B (L.pullback μ hμ.1) (fun y z => s (μ y) (μ z)) m₀ W)
    [MeasurableSpace Y] [BorelSpace Y] (Φ : Fin n → LocPot Y) :
    maMeasure B Φ {y | s (μ y) (μ y) = 0} = 0 := by
  have hZ : {y | s (μ y) (μ y) = 0} = (fun y => normSec L s (μ y)) ⁻¹' {0} := by
    ext y
    simp [normSec, (Real.exp_pos _).ne']
  have hZm : MeasurableSet {y | s (μ y) (μ y) = 0} := by
    rw [hZ]
    exact (((GlobalTheory.AbsLogNormMeas.continuous_normSec A L s hL hs).comp hμ.1).measurable)
      (measurableSet_singleton 0)
  have hnull := analyticNull B _ (isAnalyticSubset_zero A B μ hμ L s hs)
    (interior_zero_eq_empty A B μ hμ L s hs m₀ W hsnc)
  unfold maMeasure
  split_ifs with h
  · rw [Measure.coe_finset_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hae : AEMeasurable (B.chart j).symm ((volume.restrict (B.chart j).target).withDensity
        fun y => ENNReal.ofReal (h.some.χ j ((B.chart j).symm y) * locDens B Φ j y)) :=
      ((B.chart j).continuousOn_symm.aemeasurable (B.chart j).open_target.measurableSet).mono_ac
        (withDensity_absolutelyContinuous _ _)
    rw [Measure.map_apply_of_aemeasurable hae hZm]
    refine withDensity_absolutelyContinuous _ _ ?_
    have h0 := hnull j
    rw [Set.inter_comm, (B.chart j).image_source_inter_eq'] at h0
    rw [Measure.restrict_apply' (B.chart j).open_target.measurableSet, Set.inter_comm]
    exact h0
  · simp
end GlobalTheory.LogNormPullbackBound
