-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBM.embG_conj_Rn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T11:41:38.691244+00:00
-- url     : https://prove2.me/submissions/5b3bf85c-19a0-43b4-8eb4-d67bff657b57

import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_02.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisenbergLeviConjugationMeasure
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_70.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MulVecBvecApply
import Theorems.hex_6a.hex_8b.Thm_Formalism_FourierDecayAlt_P_PBM_embG_inv
import Theorems.hex_7c.hex_09.Thm_Formalism_FourierDecayAlt_P_B2x5_normSq_det_GV
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_9f.hex_76.Thm_Formalism_FourierDecayAlt_P_Ux2_block3_congr
import Theorems.hex_92.hex_ff.Thm_Formalism_FourierDecayAlt_P_Ux2_block3_mul
import Theorems.hex_f9.hex_8f.Thm_Formalism_FourierDecayAlt_P_Ux3_block3_mul
import Theorems.hex_70.hex_71.Thm_Formalism_FourierDecayAlt_P_Ux3_rn_eq
import Theorems.hex_36.hex_6d.Thm_Formalism_FourierDecayAlt_P_Ux4_block3_mul
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] PI.QnWCellW.cN_val



set_option autoImplicit false
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
open Formalism.FourierDecayAlt.P.Dx2.Tower
variable {k j ρ : ℕ}
namespace Formalism.FourierDecayAlt.P.PBM
theorem _root_.solution (y : B.Mat k ρ) (hy : y ∈ B.GV k ρ) (x : U.RC k j ρ) :
    (U.embG k j ρ y)⁻¹ * U.Rn k j ρ x * U.embG k j ρ y = U.Rn k j ρ (rnAct y⁻¹ x) := by
  have hu : IsUnit y.det := by
    have := B2x5.normSq_det_GV hy
    refine isUnit_iff_ne_zero.2 fun h0 => ?_
    rw [h0, Complex.normSq_zero] at this; exact zero_ne_one this
  have hy' : yᴴ * Hpk k ρ * y = Hpk k ρ := hy
  have ha : (y⁻¹)ᴴ * Hpk k ρ = Hpk k ρ * y := by
    have e : (y⁻¹)ᴴ * yᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, Matrix.mul_nonsing_inv _ hu, Matrix.conjTranspose_one]
    calc (y⁻¹)ᴴ * Hpk k ρ = (y⁻¹)ᴴ * (yᴴ * Hpk k ρ * y) := by rw [hy']
      _ = ((y⁻¹)ᴴ * yᴴ) * Hpk k ρ * y := by simp only [Matrix.mul_assoc]
      _ = Hpk k ρ * y := by rw [e, Matrix.one_mul]
  have haa : (y⁻¹)ᴴ * Hpk k ρ * y⁻¹ = Hpk k ρ := by
    rw [ha, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
  have hq : ∀ c : Matrix (Fin (2 * ρ + k + 1)) (Fin j) ℂ,
      (y⁻¹ * c)ᴴ * Hpk k ρ * (y⁻¹ * c) = cᴴ * Hpk k ρ * c := by
    intro c
    rw [Matrix.conjTranspose_mul]
    calc cᴴ * (y⁻¹)ᴴ * Hpk k ρ * (y⁻¹ * c) = cᴴ * ((y⁻¹)ᴴ * Hpk k ρ * y⁻¹) * c := by
          simp only [Matrix.mul_assoc]
      _ = cᴴ * Hpk k ρ * c := by rw [haa]
  have hp : ∀ c : Matrix (Fin (2 * ρ + k + 1)) (Fin j) ℂ,
      -(G.wMat j * cᴴ * Hpk k ρ) * y = -(G.wMat j * (y⁻¹ * c)ᴴ * Hpk k ρ) := by
    intro c
    rw [Matrix.conjTranspose_mul, Matrix.neg_mul]
    congr 1
    simp only [Matrix.mul_assoc]
    rw [ha]
  rw [embG_inv y hu, Ux3.rn_eq, Ux3.rn_eq, U.embG, U.embG, Ux3.block3_mul, Ux3.block3_mul]
  refine Ux2.block3_congr ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp
  · simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, rnAct,
      Equiv.apply_symm_apply]
    exact hp _
  · simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, rnAct,
      Equiv.apply_symm_apply]
    rw [hq]
  · simp
  · simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
    exact Matrix.nonsing_inv_mul _ hu
  · simp [rnAct]
  · simp
  · simp
  · simp
end Formalism.FourierDecayAlt.P.PBM
