-- Prove2me | solution 1 for Formalism.L2.Th1.D.sqrt_in_unramified_completion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T19:42:21.369128+00:00
-- url     : https://prove2.me/submissions/b85a6ad5-849c-4923-936b-c1c98efbe73f

import Definitions.hex_d5.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionRelation
import Definitions.hex_b2.hex_86.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_HomotheticLatticeIntegralS2
import Definitions.hex_33.hex_4f.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SqrtInUnramifiedCompletion
import Theorems.hex_2c.hex_83.Thm_Formalism_L2_Th1_D_GaussNormEstimates_sqrt_mem
import Theorems.hex_2e.hex_6f.Thm_Formalism_L2_Th1_D_GaussNormEstimates_rt_sq
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_Th1_D_GaussNormEstimates_omega_eq
import Theorems.hex_bc.hex_3a.Thm_Formalism_L2_Th1_D_GaussNormEstimates_not_dvd_of_inert
import Theorems.hex_46.hex_be.Thm_Formalism_L2_Th1_D_GaussNormEstimates_sigma_neg
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_11.hex_fe.Thm_Formalism_L2_Th1_A_IsDer_map_ofNat
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_0d.hex_df.Thm_Formalism_LT_TorsProof_one_mem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
open Formalism.InvariantFactorPaths.G7 (UnrOK)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension omegaK)
open GaussNormEstimates
namespace Formalism.L2.Th1.D
theorem _root_.solution : SqrtKur := by
  intro dK _ _ l _ h5 hin ι
  have h2 : 2 < l := by omega
  have hr : (ι (rt dK)) ^ 2 = ((-(dK : ℤ) : ℤ) : ℂ_[l]) := by
    rw [← map_pow, rt_sq]; simp
  have hmem : ι (rt dK) ∈ MaximalUnramifiedExtension l := sqrt_mem h2 _ _ hr (not_dvd_of_inert hin)
  have hom : ι (omegaK dK) = (1 + ι (rt dK)) / 2 := by
    have h0 : 2 * ι (omegaK dK) - 1 = ι (rt dK) := by
      rw [← omega_eq, map_sub, map_mul, map_ofNat, map_one]
    rw [← h0]; ring
  refine ⟨?_, ?_⟩
  · rw [hom]
    refine (MaximalUnramifiedExtension l).div_mem ((MaximalUnramifiedExtension l).add_mem (MaximalUnramifiedExtension l).one_mem hmem) ?_
    exact_mod_cast natCast_mem (MaximalUnramifiedExtension l) 2
  · intro σ hσ w hw
    have hR : (w + w - 1) ^ 2 = ((-(dK : ℤ) : ℤ) : MaximalUnramifiedExtension l) := by
      apply Subtype.ext
      push_cast
      rw [hw, hom]
      have := hr
      push_cast at this
      rw [← this]; ring
    have hin' : ¬ ∃ a : ZMod l, a ^ 2 = ((-(dK : ℤ) : ℤ) : ZMod l) := by
      push_cast; exact hin
    have h := sigma_neg σ hσ _ hin' _ hR
    simp only [map_sub, map_add, map_one] at h
    have h20 : (2 : MaximalUnramifiedExtension l) ≠ 0 := two_ne_zero
    apply mul_left_cancel₀ h20
    linear_combination h
end Formalism.L2.Th1.D
