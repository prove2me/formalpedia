-- Prove2me | solution 1 for Malliavin.centeredNaturalItoIntegral_bestNaturalItoIntegrand
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T11:56:22.993146+00:00
-- url     : https://prove2.me/submissions/8f8bfd45-ed86-4d55-b6c6-565eee3724c8

import Definitions.hex_1f.hex_24.Def_Malliavin_ItoConsequences
import Definitions.hex_73.hex_bf.Def_Malliavin_NaturalItoRange
import Theorems.hex_3c.hex_d9.Thm_Malliavin_centeredPartL2_coe
import Theorems.hex_f9.hex_94.Thm_Malliavin_naturalItoIntegral_bestNaturalItoIntegrand
import Theorems.hex_8f.hex_d5.Thm_Malliavin_bestNaturalItoIntegrand_centeredNaturalItoIntegral
import Theorems.hex_43.hex_1f.Thm_Malliavin_centeredWienerIntegral_coe
import Theorems.hex_2d.hex_c5.Thm_Malliavin_sub_centeredNaturalItoRangeProjection_mem_orthogonal
import Theorems.hex_dd.hex_09.Thm_Malliavin_naturalMartingaleRepresentation_iff_centeredNaturalItoRange_orthogonal_eq_bot
import Theorems.hex_e6.hex_11.Thm_Malliavin_CameronMartin_covarianceMap_apply
import Theorems.hex_22.hex_0d.Thm_Malliavin_CameronMartin_densityExponent_zero
import Theorems.hex_02.hex_55.Thm_Malliavin_CameronMartin_density_toReal
import Theorems.hex_6b.hex_2a.Thm_Malliavin_CameronMartin_density_zero
import Theorems.hex_f5.hex_7a.Thm_Malliavin_CameronMartin_expectationMap_apply
import Theorems.hex_f5.hex_ec.Thm_Malliavin_CameronMartin_inclusion_apply
import Theorems.hex_86.hex_07.Thm_Malliavin_CameronMartin_realDensity_zero
import Theorems.hex_89.hex_4e.Thm_Malliavin_CameronMartin_translated_zero
import Theorems.hex_28.hex_ac.Thm_Malliavin_centeredNaturalItoEquiv_apply
import Theorems.hex_ea.hex_fb.Thm_Malliavin_centeredNaturalItoIntegralIsometry_apply
import Theorems.hex_ad.hex_c9.Thm_Malliavin_elementaryBrownianValueLinear_apply
import Theorems.hex_4d.hex_f7.Thm_Malliavin_mem_symmetricSubmodule
attribute [local simp] Malliavin.CameronMartin.covarianceMap_apply
attribute [local simp] Malliavin.CameronMartin.densityExponent_zero
attribute [local simp] Malliavin.CameronMartin.density_toReal
attribute [local simp] Malliavin.CameronMartin.density_zero
attribute [local simp] Malliavin.CameronMartin.expectationMap_apply
attribute [local simp] Malliavin.CameronMartin.inclusion_apply
attribute [local simp] Malliavin.CameronMartin.realDensity_zero
attribute [local simp] Malliavin.CameronMartin.translated_zero
attribute [local simp] Malliavin.centeredNaturalItoEquiv_apply
attribute [local simp] Malliavin.centeredNaturalItoIntegralIsometry_apply
attribute [local simp] Malliavin.elementaryBrownianValueLinear_apply
attribute [local simp] Malliavin.mem_symmetricSubmodule


attribute [local simp] Malliavin.centeredPartL2_coe
attribute [local simp] Malliavin.bestNaturalItoIntegrand_centeredNaturalItoIntegral
attribute [local simp] Malliavin.centeredWienerIntegral_coe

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
omit [CompleteSpace W] [BorelSpace W]
namespace Malliavin
theorem _root_.solution
    (hB : IsPreBrownianReal B P) (hsm : ∀ t, StronglyMeasurable (B t))
    {𝓅 : Filtration ℝ≥0 ‹MeasurableSpace W›}
    (hnat : 𝓅 = Filtration.natural B hsm)
    (hMRT : NaturalMartingaleRepresentation hB hsm hnat)
    (G : (CameronMartin.expectationMap P).ker) :
    centeredNaturalItoIntegralIsometry hB hsm hnat
      (bestNaturalItoIntegrand hB hsm hnat G) = G := by
  have hres := sub_centeredNaturalItoRangeProjection_mem_orthogonal hB hsm hnat G
  have horth :=
    (naturalMartingaleRepresentation_iff_centeredNaturalItoRange_orthogonal_eq_bot
      hB hsm hnat).mp hMRT
  rw [horth] at hres
  have hproj : G = (centeredNaturalItoRangeProjection hB hsm hnat G :
      (CameronMartin.expectationMap P).ker) :=
    sub_eq_zero.mp (by simpa using hres)
  apply Subtype.ext
  rw [centeredNaturalItoIntegralIsometry_apply,
    naturalItoIntegral_bestNaturalItoIntegrand]
  exact congrArg Subtype.val hproj.symm
end Malliavin
