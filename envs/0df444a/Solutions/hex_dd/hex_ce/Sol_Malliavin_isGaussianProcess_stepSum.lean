-- Prove2me | solution 1 for Malliavin.isGaussianProcess_stepSum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T11:01:14.941169+00:00
-- url     : https://prove2.me/submissions/23d0f81f-3458-44a7-a93e-0c1452fb3de0

import Definitions.hex_cf.hex_aa.Def_Malliavin_CameronMartinTheorem
import Definitions.hex_c9.hex_8a.Def_Malliavin_IteratedIntegral
import Definitions.hex_ff.hex_5c.Def_Malliavin_WienerIntegral
import Theorems.hex_e6.hex_11.Thm_Malliavin_CameronMartin_covarianceMap_apply
import Theorems.hex_22.hex_0d.Thm_Malliavin_CameronMartin_densityExponent_zero
import Theorems.hex_02.hex_55.Thm_Malliavin_CameronMartin_density_toReal
import Theorems.hex_6b.hex_2a.Thm_Malliavin_CameronMartin_density_zero
import Theorems.hex_f5.hex_7a.Thm_Malliavin_CameronMartin_expectationMap_apply
import Theorems.hex_f5.hex_ec.Thm_Malliavin_CameronMartin_inclusion_apply
import Theorems.hex_86.hex_07.Thm_Malliavin_CameronMartin_realDensity_zero
import Theorems.hex_89.hex_4e.Thm_Malliavin_CameronMartin_translated_zero
import Theorems.hex_4d.hex_f7.Thm_Malliavin_mem_symmetricSubmodule
attribute [local simp] Malliavin.CameronMartin.covarianceMap_apply
attribute [local simp] Malliavin.CameronMartin.densityExponent_zero
attribute [local simp] Malliavin.CameronMartin.density_toReal
attribute [local simp] Malliavin.CameronMartin.density_zero
attribute [local simp] Malliavin.CameronMartin.expectationMap_apply
attribute [local simp] Malliavin.CameronMartin.inclusion_apply
attribute [local simp] Malliavin.CameronMartin.realDensity_zero
attribute [local simp] Malliavin.CameronMartin.translated_zero
attribute [local simp] Malliavin.mem_symmetricSubmodule



set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace
universe u_1 u_2 u_3 u_4 u_5
open Malliavin
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
open CameronMartin
namespace Malliavin
theorem _root_.solution (hB : IsPreBrownianReal B P) :
    IsGaussianProcess (stepSum B) P := by
  refine hB.isGaussianProcess.of_isGaussianProcess fun v ↦ ⟨v.support,
    LinearMap.toContinuousLinearMap (∑ t : v.support, (v t) • LinearMap.proj t), fun ω ↦ ?_⟩
  simp only [stepSum, Finsupp.sum, Finset.restrict, LinearMap.coe_toContinuousLinearMap',
    LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  exact (Finset.sum_attach v.support fun t ↦ v t * B t ω).symm
end Malliavin
