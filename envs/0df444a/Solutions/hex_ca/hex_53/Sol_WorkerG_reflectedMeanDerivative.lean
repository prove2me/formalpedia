-- Prove2me | solution 1 for WorkerG.reflectedMeanDerivative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:49:57.26343+00:00
-- url     : https://prove2.me/submissions/345beea0-1197-4d2c-9f95-abc702d82732

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.AEDisjoint
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Definitions.hex_c0.hex_c9.Def_Kyprianou_Ch05_RenewalEpochProcess
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_42.hex_f5.Def_Kyprianou_Ch05_RiskConditionalPassage
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Theorems.hex_97.hex_61.Thm_Kyprianou_Ch04_cor412_integrated_tail_transform
import Theorems.hex_cd.hex_a7.Thm_Kyprianou_Ch03_spectrallyNegativePsi_zero

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal
set_option autoImplicit false
open MeasureTheory Set Filter
open Set MeasureTheory
open scoped NNReal ENNReal
open scoped ENNReal NNReal Topology
open MeasureTheory Set Function Filter ProbabilityTheory
open MeasureTheory Set Filter AvramDividend.Classical
open MeasureTheory ProbabilityTheory Set Filter Topology Complex
open MeasureTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology

theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (G : Filtration NNReal (inferInstance : MeasurableSpace Ω))
    (L : SpectrallyNegativeLevy P G) (hBV : L.BoundedVariation)
    (hd : 0 < L.drift) (nu : Measure ℝ)
    (hnu : L.ν = nu.map (fun z => -z))
    (hfin : ∀ y > 0, nu (Ioi y) ≠ ⊤)
    (m : ℝ) (hm : 0 < m)
    (hM : m = ∫ y in Ioi (0 : ℝ), (nu (Ioi y)).toReal ∂volume) :
    derivWithin L.ψ (Ici 0) 0 = L.drift - m := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let b : ℝ → ℝ := fun y => (nu (Ioi y)).toReal
  let f : ℝ → ℝ → ℝ := fun a y => b y * Real.exp (-a*y)
  have hb : Integrable b μ := by
    by_contra hn
    have hz := integral_undef hn
    change m = ∫ y, b y ∂μ at hM
    rw [hz] at hM
    linarith
  have hbound (a : ℝ) (ha : 0 < a) : ∀ᵐ y ∂μ, ‖f a y‖ ≤ b y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hby : 0 ≤ b y := ENNReal.toReal_nonneg
    have he : Real.exp (-a*y) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hy.le)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hby (Real.exp_nonneg _))]
    exact mul_le_of_le_one_right hby he
  have hfmeas (a : ℝ) : AEStronglyMeasurable (f a) μ :=
    hb.aestronglyMeasurable.mul ((by fun_prop : Measurable (fun y : ℝ => Real.exp (-a*y))).aestronglyMeasurable)
  have hlim : Tendsto (fun a : ℝ => ∫ y, f a y ∂μ) (𝓝[Ioi 0] 0) (𝓝 m) := by
    rw [hM]
    apply tendsto_integral_filter_of_dominated_convergence b
    · exact Eventually.of_forall hfmeas
    · filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)] with a ha
      exact hbound a ha
    · exact hb
    · apply Eventually.of_forall
      intro y
      have hc : Continuous (fun a : ℝ => f a y) := by dsimp [f]; fun_prop
      simpa [f, b] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hpos : ∀ᶠ a in 𝓝[Ioi (0 : ℝ)] 0, 0 < ∫ y, f a y ∂μ :=
    (tendsto_order.1 hlim).1 0 hm
  have heq : ∀ᶠ a in 𝓝[Ioi (0 : ℝ)] 0,
      L.ψ a / a = L.drift - ∫ y, f a y ∂μ := by
    filter_upwards [eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0), hpos] with a ha hp
    have ha' : 0 < a := ha
    have hi : Integrable (f a) μ := hb.mono' (hfmeas a) (hbound a ha')
    have hnn : ∀ᵐ y ∂μ, 0 ≤ f a y :=
      Eventually.of_forall (fun y => mul_nonneg ENNReal.toReal_nonneg (Real.exp_nonneg _))
    have htr := Kyprianou.Ch04.cor412_integrated_tail_transform P G L hBV hd a ha'
    have ht : (∫⁻ y in Ioi (0 : ℝ), L.ν (Iio (-y)) * ENNReal.ofReal (Real.exp (-a*y))) =
        ENNReal.ofReal (∫ y, f a y ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal hi hnn]
      apply setLIntegral_congr_fun measurableSet_Ioi
      intro y hy
      have hr : L.ν (Iio (-y)) = nu (Ioi y) := by
        rw [hnu, Measure.map_apply (by fun_prop) measurableSet_Iio]
        congr 1
        ext z
        simp only [mem_preimage, mem_Iio, mem_Ioi, neg_lt_neg_iff]
      change L.ν (Iio (-y)) * ENNReal.ofReal (Real.exp (-a*y)) = ENNReal.ofReal (b y * Real.exp (-a*y))
      rw [hr]
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hfin y hy)]
    rw [ht] at htr
    have hg : 0 < (L.drift*a - L.ψ a)/a := by
      by_contra hn
      rw [ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hn)] at htr
      exact (ne_of_gt (ENNReal.ofReal_pos.mpr hp)) htr
    have hreal := congrArg ENNReal.toReal htr
    rw [ENNReal.toReal_ofReal hp.le, ENNReal.toReal_ofReal hg.le] at hreal
    field_simp [ha'.ne'] at hreal ⊢
    nlinarith
  have hslope : Tendsto (slope L.ψ 0) (𝓝[Ioi (0 : ℝ)] 0) (𝓝 (L.drift - m)) := by
    have hh := tendsto_const_nhds.sub hlim (a := L.drift)
    apply hh.congr'
    filter_upwards [heq] with a h
    simp [slope_def_field, Kyprianou.Ch03.spectrallyNegativePsi_zero P G L, h]
  have hderiv : HasDerivWithinAt L.ψ (L.drift - m) (Ici 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hs : Ici (0 : ℝ) \ {0} = Ioi 0 := by ext y; simp
    rw [hs]
    exact hslope
  exact hderiv.derivWithin (uniqueDiffOn_Ici 0 0 self_mem_Ici)
