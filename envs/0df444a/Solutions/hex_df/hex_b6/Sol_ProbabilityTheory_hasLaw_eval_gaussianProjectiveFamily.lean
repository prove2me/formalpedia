-- Prove2me | solution 1 for ProbabilityTheory.hasLaw_eval_gaussianProjectiveFamily
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:14:09.744614+00:00
-- url     : https://prove2.me/submissions/1c96ba3f-7c5d-4a01-b67b-8de5b1ce2682

import Theorems.hex_d8.hex_3d.Thm_IndepSets_setIntegral_eq_mul_BM8fd8dc52
import Theorems.hex_21.hex_7b.Thm_Indep_singleton_indepSets
import Theorems.hex_27.hex_68.Thm_InnerProductSpace_volume_closedBall_div
import Theorems.hex_e4.hex_d8.Thm_InnerProductSpace_volume_closedBall_div_u0027__p2m_00b40815a546_BM8fd8dc52
import Theorems.hex_3c.hex_ba.Thm_MeasurableEquiv_coe_toLp_symm_eq
import Theorems.hex_d1.hex_fb.Thm_MeasurableSpace_comap_process
import Theorems.hex_06.hex_90.Thm_MeasurableSpace_generateFrom_singleton_eq_comap_indicator_one
import Theorems.hex_60.hex_39.Thm_MeasureTheory_Measure_addHaar_closedEBall
import Theorems.hex_a6.hex_4e.Thm_MeasureTheory_Measure_addHaar_closedEBall_center
import Theorems.hex_01.hex_42.Thm_MeasureTheory_Measure_addHaar_closedEBall_div
import Theorems.hex_d4.hex_7c.Thm_MeasureTheory_innerRegular_projectiveFamilyContent
import Theorems.hex_12.hex_07.Thm_MeasureTheory_isClosed_of_mem_closedCompactCylinders
import Theorems.hex_44.hex_86.Thm_MeasureTheory_isCompactSystem_closedCompactCylinders
import Theorems.hex_2f.hex_21.Thm_MeasureTheory_isProjectiveLimit_projectiveLimit_BM8fd8dc52
import Theorems.hex_ca.hex_f2.Thm_MeasureTheory_isSigmaSubadditive_projectiveFamilyContent
import Theorems.hex_6e.hex_d5.Thm_MeasureTheory_isSigmaSubadditive_projectiveFamilyContent_of_innerRegular
import Theorems.hex_7a.hex_2a.Thm_MeasureTheory_projectiveFamilyContent_iUnion_eq_tsum
import Theorems.hex_9c.hex_80.Thm_MeasureTheory_projectiveFamilyContent_iUnion_eq_tsum_of_innerRegular
import Theorems.hex_ff.hex_14.Thm_NNReal_add_sub_two_mul_min_eq_max
import Theorems.hex_9e.hex_11.Thm_ProbabilityTheory_HasGaussianLaw_charFun_map_real
import Theorems.hex_cd.hex_c4.Thm_ProbabilityTheory_centralMoment_of_integral_id_eq_zero
import Theorems.hex_95.hex_bc.Thm_ProbabilityTheory_covariance_fun_add_left
import Theorems.hex_13.hex_11.Thm_ProbabilityTheory_covariance_fun_add_right
import Theorems.hex_53.hex_3d.Thm_ProbabilityTheory_eq_gaussianReal_integral_variance
import Theorems.hex_80.hex_27.Thm_ProbabilityTheory_integral_id_gaussianProjectiveFamily
import Theorems.hex_bb.hex_aa.Thm_ProbabilityTheory_singleton_indepSets_comap_iff
import Theorems.hex_91.hex_c2.Thm_ProbabilityTheory_variance_eval_gaussianProjectiveFamily
import Theorems.hex_8b.hex_15.Thm_ProbabilityTheory_variance_fun_div
import Theorems.hex_02.hex_a1.Thm_condExp_inner_of_aestronglyMeasurable_left
import Theorems.hex_6b.hex_17.Thm_condExp_inner_of_aestronglyMeasurable_right
import Theorems.hex_14.hex_ce.Thm_integrable_inner
import Theorems.hex_e7.hex_00.Thm_measurableSpace_le_iff
import Theorems.hex_e5.hex_33.Thm_nonempty_parallelepiped
import Theorems.hex_12.hex_8d.Thm_volume_of_nonempty_of_subsingleton
import Theorems.hex_7c.hex_5b.Thm_zero_mem_parallelepiped
import Definitions.hex_b9.hex_4d.Def_BrownianMotion_Gaussian_ProjectiveLimit_F001

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Pre-Brownian motion as a projective limit

-/


open MeasureTheory NormedSpace Set
open scoped ENNReal NNReal

namespace L2

variable {ι : Type*} [Finite ι]
variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}

/- In an `L2` space, the matrix of intersections of pairs of sets is positive semi-definite. -/

end L2

open ProbabilityTheory

variable {ι : Type*} {d : ℕ}

variable [DecidableEq ι]

theorem solution {I : Finset ℝ≥0} (s : I) :
    HasLaw (fun x ↦ x s) (gaussianReal 0 s) (gaussianProjectiveFamily I) := {
  aemeasurable := Measurable.aemeasurable <| by fun_prop
  map_eq := by
    rw [HasGaussianLaw.map_eq_gaussianReal, variance_eval_gaussianProjectiveFamily,
      Real.toNNReal_coe]
    swap
    · exact IsGaussian.hasGaussianLaw_id.eval s
    conv => enter [1, 1, 2]; change fun x ↦ ContinuousLinearMap.proj (R := ℝ) s x
    rw [ContinuousLinearMap.integral_comp_id_comm, integral_id_gaussianProjectiveFamily, map_zero]
    exact IsGaussian.integrable_id
}
