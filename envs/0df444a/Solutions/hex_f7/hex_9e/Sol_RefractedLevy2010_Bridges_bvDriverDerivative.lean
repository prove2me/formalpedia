-- Prove2me | solution 1 for RefractedLevy2010.Bridges.bvDriverDerivative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T11:08:37.451273+00:00
-- url     : https://prove2.me/submissions/02a7d04b-e21b-4eb5-8357-7285b8fff017

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Theorems.hex_35.hex_95.Thm_RefractedLevy2010_Bridges_bvDriftLossMonotone
import Theorems.hex_fc.hex_6d.Thm_RefractedLevy2010_Bridges_bvDriftLaplaceDeficit
import Theorems.hex_72.hex_c9.Thm_RefractedLevy2010_Bridges_monotoneLossDerivativeZero

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (hBV : X.BoundedVariation) :
    ∀ᵐ ω ∂P, ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
      HasDerivAt (fun t => X.X t.toNNReal ω) X.drift t := by
  letI := X.isProbability
  let S : ℝ → Ω → ℝ := fun t ω => (t.toNNReal : ℝ)*X.drift - X.X t.toNNReal ω
  have hXM := rightContinuous_measurable_sections_joint_evaluation X.X
    (fun t => (X.adapted t).mono (𝓕.le t) le_rfl) X.rightCont
  have hTime : Measurable (fun z : ℝ × Ω => (z.1.toNNReal : ℝ)) :=
    NNReal.continuous_coe.measurable.comp (measurable_real_toNNReal.comp measurable_fst)
  have hS : Measurable (Function.uncurry S) :=
    (hTime.mul measurable_const).sub
      (hXM.comp ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd))
  have hMono : ∀ᵐ ω ∂P, Monotone (fun t => S t ω) :=
    (RefractedLevy2010.Bridges.bvDriftLossMonotone X hBV).mono
      (fun ω h _ _ hst => h (Real.toNNReal_mono hst))
  have hZero := RefractedLevy2010.Bridges.monotoneLossDerivativeZero P S hS hMono
    (RefractedLevy2010.Bridges.bvDriftLaplaceDeficit X hBV)
  filter_upwards [hZero] with ω hω
  filter_upwards [hω,ae_restrict_mem measurableSet_Ioi (μ := volume)] with t ht htpos
  have hdt := ((hasDerivAt_id t).mul_const X.drift).sub ht
  have ht' : 0 < t := htpos
  have hEq : (fun s => s*X.drift - S s ω) =ᶠ[𝓝 t] fun s => X.X s.toNNReal ω := by
    filter_upwards [Ioi_mem_nhds ht'] with s hs
    simp [S,max_eq_left (mem_Ioi.mp hs).le]
  have htEq : t*X.drift-S t ω = X.X t.toNNReal ω := hEq.eq_of_nhds
  have hd' : HasDerivAt (fun s => s*X.drift - S s ω) X.drift t := by
    have H := hdt
    simp only [one_mul, sub_zero] at H
    exact H.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
  exact hd'.congr_of_eventuallyEq hEq.symm
