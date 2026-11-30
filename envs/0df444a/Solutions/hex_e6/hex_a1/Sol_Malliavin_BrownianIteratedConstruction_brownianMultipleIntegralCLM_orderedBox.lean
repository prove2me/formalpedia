-- Prove2me | solution 1 for Malliavin.BrownianIteratedConstruction.brownianMultipleIntegralCLM_orderedBox
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T13:22:06.730511+00:00
-- url     : https://prove2.me/submissions/b5b57bf1-ec13-4cc4-90b1-2ef119bdf909

import Definitions.hex_bb.hex_a3.Def_Malliavin_BrownianMultipleIntegral
import Definitions.hex_11.hex_12.Def_Malliavin_BrownianMultipleIntegralBox
import Theorems.hex_45.hex_2a.Thm_Malliavin_BrownianIteratedConstruction_restrictToSimplex_symmetrizeL_boxKernel
import Theorems.hex_d1.hex_da.Thm_Malliavin_BrownianIteratedConstruction_brownianMultipleIntegralCLM_apply
import Theorems.hex_1a.hex_83.Thm_Malliavin_BrownianIteratedConstruction_brownianPositiveTowerLI_single
import Theorems.hex_71.hex_e2.Thm_Malliavin_BrownianIteratedConstruction_brownianSimplexIntegralLI_apply
import Theorems.hex_ee.hex_7c.Thm_Malliavin_BrownianIteratedConstruction_simplexIntegral_orderedBoxSimplexKernel
import Theorems.hex_e6.hex_11.Thm_Malliavin_CameronMartin_covarianceMap_apply
import Theorems.hex_22.hex_0d.Thm_Malliavin_CameronMartin_densityExponent_zero
import Theorems.hex_02.hex_55.Thm_Malliavin_CameronMartin_density_toReal
import Theorems.hex_6b.hex_2a.Thm_Malliavin_CameronMartin_density_zero
import Theorems.hex_f5.hex_7a.Thm_Malliavin_CameronMartin_expectationMap_apply
import Theorems.hex_f5.hex_ec.Thm_Malliavin_CameronMartin_inclusion_apply
import Theorems.hex_86.hex_07.Thm_Malliavin_CameronMartin_realDensity_zero
import Theorems.hex_89.hex_4e.Thm_Malliavin_CameronMartin_translated_zero
import Theorems.hex_32.hex_24.Thm_Malliavin_IteratedIntegralFamily_box_zero
import Theorems.hex_8f.hex_d5.Thm_Malliavin_bestNaturalItoIntegrand_centeredNaturalItoIntegral
import Theorems.hex_28.hex_ac.Thm_Malliavin_centeredNaturalItoEquiv_apply
import Theorems.hex_ea.hex_fb.Thm_Malliavin_centeredNaturalItoIntegralIsometry_apply
import Theorems.hex_3c.hex_d9.Thm_Malliavin_centeredPartL2_coe
import Theorems.hex_43.hex_1f.Thm_Malliavin_centeredWienerIntegral_coe
import Theorems.hex_af.hex_0d.Thm_Malliavin_elementaryBrownianCoefficientCLM_apply
import Theorems.hex_ad.hex_c9.Thm_Malliavin_elementaryBrownianValueLinear_apply
import Theorems.hex_74.hex_a6.Thm_Malliavin_elementaryPredictableCoefficientCLM_apply
import Theorems.hex_ed.hex_87.Thm_Malliavin_expectationL2_wienerIntegral
import Theorems.hex_4d.hex_f7.Thm_Malliavin_mem_symmetricSubmodule
import Theorems.hex_c6.hex_72.Thm_Malliavin_symmetrizeL_eq_self_iff
attribute [local simp] Malliavin.BrownianIteratedConstruction.brownianPositiveTowerLI_single
attribute [local simp] Malliavin.BrownianIteratedConstruction.brownianSimplexIntegralLI_apply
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
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal InnerProductSpace
noncomputable section
open Malliavin Malliavin.BrownianIteratedConstruction
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [CompleteSpace W] [MeasurableSpace W] [BorelSpace W]
  [SecondCountableTopology W]
  {P : Measure W} [IsGaussian P]
  {B : ℝ≥0 → W → ℝ}
omit [CompleteSpace W] [BorelSpace W]
namespace Malliavin.BrownianIteratedConstruction
theorem _root_.solution
    (hB : IsPreBrownianReal B P) (hsm : ∀ t, StronglyMeasurable (B t))
    {n : ℕ} (a : OrderedBoxIndex n) :
    brownianMultipleIntegralCLM hB n (boxKernel a.u a.v) =
      chainIntegralLp hB a.u a.v := by
  cases n with
  | zero =>
      rw [brownianMultipleIntegralCLM_apply]
      have hfixed :
          symmetrizeL ℝ (μ := nonnegativeLebesgueMeasure) 0 2
              (boxKernel a.u a.v) =
            boxKernel a.u a.v := by
        rw [symmetrizeL_eq_self_iff]
        intro σ
        have hσ : σ = 1 := Subsingleton.elim _ _
        subst σ
        exact Eventually.of_forall fun _ ↦ rfl
      simp only [Nat.factorial_zero, Nat.cast_one, one_smul, hfixed]
      apply Lp.ext
      exact (IteratedIntegralFamily.box_zero (B := B)
        (family hB hsm positiveOrderedBoxDense) a.u a.v).trans
          (coeFn_chainIntegralLp hB a.u a.v).symm
  | succ n =>
      rw [brownianMultipleIntegralCLM_apply]
      change ((n + 1).factorial : ℝ) •
          simplexIntegral hB (n + 1)
            (restrictToSimplex (n + 1)
              (symmetrizeL ℝ (μ := nonnegativeLebesgueMeasure) (n + 1) 2
                (boxKernel a.u a.v))) =
        chainIntegralLp hB a.u a.v
      rw [restrictToSimplex_symmetrizeL_boxKernel a, map_smul, smul_smul]
      have hfac : ((n + 1).factorial : ℝ) ≠ 0 := by
        exact_mod_cast (n + 1).factorial_ne_zero
      rw [mul_inv_cancel₀ hfac, one_smul]
      exact simplexIntegral_orderedBoxSimplexKernel hB hsm
        (positiveOrderedBoxDense n) a
end Malliavin.BrownianIteratedConstruction
