-- Prove2me | solution 1 for Malliavin.BrownianIteratedConstruction.inner_iteratedKernelPurePower_boxKernel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T13:33:27.926669+00:00
-- url     : https://prove2.me/submissions/61d82369-a35d-4880-a4c9-e145e9989dae

import Definitions.hex_e5.hex_5c.Def_Malliavin_BrownianWickPurePowerComparison
import Definitions.hex_cd.hex_43.Def_Malliavin_BrownianMultipleIntegralBoxSpan
import Definitions.hex_63.hex_fb.Def_Malliavin_PastCylinderDensity
import Definitions.hex_4b.hex_33.Def_Malliavin_BrownianPurePowerDuality
import Theorems.hex_1a.hex_83.Thm_Malliavin_BrownianIteratedConstruction_brownianPositiveTowerLI_single
import Theorems.hex_71.hex_e2.Thm_Malliavin_BrownianIteratedConstruction_brownianSimplexIntegralLI_apply
import Theorems.hex_40.hex_2e.Thm_Malliavin_BrownianIteratedConstruction_polynomialFamilyLinearMap_X_pow
import Theorems.hex_e6.hex_11.Thm_Malliavin_CameronMartin_covarianceMap_apply
import Theorems.hex_22.hex_0d.Thm_Malliavin_CameronMartin_densityExponent_zero
import Theorems.hex_02.hex_55.Thm_Malliavin_CameronMartin_density_toReal
import Theorems.hex_6b.hex_2a.Thm_Malliavin_CameronMartin_density_zero
import Theorems.hex_f5.hex_7a.Thm_Malliavin_CameronMartin_expectationMap_apply
import Theorems.hex_f5.hex_ec.Thm_Malliavin_CameronMartin_inclusion_apply
import Theorems.hex_86.hex_07.Thm_Malliavin_CameronMartin_realDensity_zero
import Theorems.hex_89.hex_4e.Thm_Malliavin_CameronMartin_translated_zero
import Theorems.hex_8f.hex_d5.Thm_Malliavin_bestNaturalItoIntegrand_centeredNaturalItoIntegral
import Theorems.hex_28.hex_ac.Thm_Malliavin_centeredNaturalItoEquiv_apply
import Theorems.hex_ea.hex_fb.Thm_Malliavin_centeredNaturalItoIntegralIsometry_apply
import Theorems.hex_3c.hex_d9.Thm_Malliavin_centeredPartL2_coe
import Theorems.hex_43.hex_1f.Thm_Malliavin_centeredWienerIntegral_coe
import Theorems.hex_38.hex_7f.Thm_Malliavin_coeFn_iteratedKernelPurePower
import Theorems.hex_af.hex_0d.Thm_Malliavin_elementaryBrownianCoefficientCLM_apply
import Theorems.hex_ad.hex_c9.Thm_Malliavin_elementaryBrownianValueLinear_apply
import Theorems.hex_74.hex_a6.Thm_Malliavin_elementaryPredictableCoefficientCLM_apply
import Theorems.hex_ed.hex_87.Thm_Malliavin_expectationL2_wienerIntegral
import Theorems.hex_4d.hex_f7.Thm_Malliavin_mem_symmetricSubmodule
attribute [local simp] Malliavin.BrownianIteratedConstruction.brownianPositiveTowerLI_single
attribute [local simp] Malliavin.BrownianIteratedConstruction.brownianSimplexIntegralLI_apply
attribute [local simp] Malliavin.BrownianIteratedConstruction.polynomialFamilyLinearMap_X_pow
attribute [local simp] Malliavin.CameronMartin.covarianceMap_apply
attribute [local simp] Malliavin.CameronMartin.densityExponent_zero
attribute [local simp] Malliavin.CameronMartin.density_toReal
attribute [local simp] Malliavin.CameronMartin.density_zero
attribute [local simp] Malliavin.CameronMartin.expectationMap_apply
attribute [local simp] Malliavin.CameronMartin.inclusion_apply
attribute [local simp] Malliavin.CameronMartin.realDensity_zero
attribute [local simp] Malliavin.CameronMartin.translated_zero
attribute [local simp] Malliavin.bestNaturalItoIntegrand_centeredNaturalItoIntegral
attribute [local simp] Malliavin.centeredNaturalItoEquiv_apply
attribute [local simp] Malliavin.centeredNaturalItoIntegralIsometry_apply
attribute [local simp] Malliavin.centeredPartL2_coe
attribute [local simp] Malliavin.centeredWienerIntegral_coe
attribute [local simp] Malliavin.elementaryBrownianCoefficientCLM_apply
attribute [local simp] Malliavin.elementaryBrownianValueLinear_apply
attribute [local simp] Malliavin.elementaryPredictableCoefficientCLM_apply
attribute [local simp] Malliavin.expectationL2_wienerIntegral
attribute [local simp] Malliavin.mem_symmetricSubmodule



set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace
noncomputable section
open Malliavin Malliavin.BrownianIteratedConstruction
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [CompleteSpace W] [MeasurableSpace W] [BorelSpace W]
  [SecondCountableTopology W]
  {P : Measure W} [IsGaussian P]
  {B : ℝ≥0 → W → ℝ}
omit [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    [MeasurableSpace W] [BorelSpace W] [SecondCountableTopology W] [IsGaussian P]
namespace Malliavin.BrownianIteratedConstruction
theorem _root_.solution (n : ℕ)
    (f : Lp ℝ 2 nonnegativeLebesgueMeasure) (u v : Fin n → ℝ≥0) :
    inner ℝ (iteratedKernelPurePower n f) (boxKernel u v) =
      ∏ i, inner ℝ f (iocIndicator (u i) (v i)) := by
  rw [MeasureTheory.L2.inner_def]
  have hpure := coeFn_iteratedKernelPurePower n f
  have hbox : (boxKernel u v : (Fin n → ℝ≥0) → ℝ) =ᵐ[iteratedKernelMeasure n]
      (orderedBox u v).indicator fun _ ↦ (1 : ℝ) :=
    indicatorConstLp_coeFn
  calc
    (∫ t, inner ℝ (iteratedKernelPurePower n f t) (boxKernel u v t)
        ∂iteratedKernelMeasure n) =
        ∫ t, ∏ i, f (t i) *
          (Set.Ioc (u i) (v i)).indicator (fun _ ↦ (1 : ℝ)) (t i)
          ∂iteratedKernelMeasure n := by
      apply integral_congr_ae
      filter_upwards [hpure, hbox] with t hpure_t hbox_t
      rw [hpure_t, hbox_t]
      simp only [RCLike.inner_apply, conj_trivial, iteratedKernelPurePowerFun]
      by_cases ht : t ∈ orderedBox u v
      · rw [Set.indicator_of_mem ht]
        have hti : ∀ i, t i ∈ Set.Ioc (u i) (v i) := by
          intro i
          exact ht i (Set.mem_univ i)
        simp only [hti, Set.indicator_of_mem, mul_one, one_mul]
      · rw [Set.indicator_of_notMem ht, zero_mul]
        have hnot : ¬ ∀ i, t i ∈ Set.Ioc (u i) (v i) := by
          intro hall
          exact ht fun i _ ↦ hall i
        push Not at hnot
        obtain ⟨i, hi⟩ := hnot
        symm
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        rw [Set.indicator_of_notMem hi, mul_zero]
    _ = ∏ i, ∫ x, f x *
          (Set.Ioc (u i) (v i)).indicator (fun _ ↦ (1 : ℝ)) x
          ∂nonnegativeLebesgueMeasure := by
      change (∫ t, ∏ i, f (t i) *
          (Set.Ioc (u i) (v i)).indicator (fun _ ↦ (1 : ℝ)) (t i)
          ∂(Measure.pi fun _ : Fin n ↦ nonnegativeLebesgueMeasure)) = _
      exact integral_fintype_prod_eq_prod
        (E := fun _ : Fin n ↦ ℝ≥0)
        (f := fun i x ↦ f x *
          (Set.Ioc (u i) (v i)).indicator (fun _ ↦ (1 : ℝ)) x)
        (μ := fun _ : Fin n ↦ nonnegativeLebesgueMeasure)
    _ = ∏ i, inner ℝ f (iocIndicator (u i) (v i)) := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := measurableSet_Ioc)
        (hμs := nonnegativeLebesgueMeasure_Ioc_ne_top (u i) (v i))
        (c := (1 : ℝ))] with x hx
      unfold iocIndicator
      rw [hx]
      simp only [RCLike.inner_apply, conj_trivial]
      ring
end Malliavin.BrownianIteratedConstruction
