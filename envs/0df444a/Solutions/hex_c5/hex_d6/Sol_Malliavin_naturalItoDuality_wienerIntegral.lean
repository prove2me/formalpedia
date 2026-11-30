-- Prove2me | solution 1 for Malliavin.naturalItoDuality_wienerIntegral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T12:42:01.814151+00:00
-- url     : https://prove2.me/submissions/2c31c13f-876d-425b-8fd3-fa2193272006

import Definitions.hex_73.hex_bf.Def_Malliavin_NaturalItoRange
import Definitions.hex_8f.hex_53.Def_Malliavin_ClarkOconeExamples
import Definitions.hex_f3.hex_5c.Def_Malliavin_NaturalItoDuality
import Theorems.hex_ed.hex_87.Thm_Malliavin_expectationL2_wienerIntegral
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
import Theorems.hex_7e.hex_28.Thm_Malliavin_deterministicTimeEmbedding_eq_tensor
import Theorems.hex_ad.hex_c9.Thm_Malliavin_elementaryBrownianValueLinear_apply
import Theorems.hex_9b.hex_21.Thm_Malliavin_inner_naturalItoIntegral_wienerIntegral
import Theorems.hex_4d.hex_f7.Thm_Malliavin_mem_symmetricSubmodule
import Theorems.hex_04.hex_12.Thm_Malliavin_predictableProjection_deterministic
import Theorems.hex_77.hex_eb.Thm_Malliavin_timeDerivative_mderivClosure_wienerIntegral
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
attribute [local simp] Malliavin.elementaryBrownianValueLinear_apply
attribute [local simp] Malliavin.mem_symmetricSubmodule


attribute [local simp] Malliavin.expectationL2_wienerIntegral

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace
noncomputable section
open Malliavin
variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [CompleteSpace W] [MeasurableSpace W] [BorelSpace W]
  [SecondCountableTopology W]
  {P : Measure W} [IsGaussian P]
  {B : ℝ≥0 → W → ℝ}
namespace Malliavin
theorem _root_.solution
    (hB : IsPreBrownianReal B P) (L : ℝ≥0 → StrongDual ℝ W)
    (hL : ∀ t w, B t w = L t w) (hgen : IsWienerGenerated B)
    (hsm : ∀ t, StronglyMeasurable (B t))
    {𝓅 : Filtration ℝ≥0 ‹MeasurableSpace W›}
    (hnat : 𝓅 = Filtration.natural B hsm)
    (g : Lp ℝ 2 nonnegativeLebesgueMeasure)
    (U : PredictableProcessL2 𝓅 P) :
    inner ℝ (wienerIntegral hB g - expectationL2 (wienerIntegral hB g))
        (naturalItoIntegral hB hsm hnat U) =
      inner ℝ (predictableProjection 𝓅
        (timeDerivative hB L hL hgen
          (mderivClosure P (wienerIntegral hB g)))) U := by
  rw [expectationL2_wienerIntegral, sub_zero,
    timeDerivative_mderivClosure_wienerIntegral,
    ← deterministicTimeEmbedding_eq_tensor, predictableProjection_deterministic]
  calc
    inner ℝ (wienerIntegral hB g) (naturalItoIntegral hB hsm hnat U) =
        inner ℝ (naturalItoIntegral hB hsm hnat U) (wienerIntegral hB g) :=
      real_inner_comm _ _
    _ = inner ℝ U (deterministicPredictableEmbedding 𝓅 g) :=
      inner_naturalItoIntegral_wienerIntegral hB hsm hnat U g
    _ = inner ℝ (deterministicPredictableEmbedding 𝓅 g) U :=
      real_inner_comm _ _
end Malliavin
