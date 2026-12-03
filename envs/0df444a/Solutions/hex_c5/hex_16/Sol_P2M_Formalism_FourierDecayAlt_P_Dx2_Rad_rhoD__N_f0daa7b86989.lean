-- Prove2me | solution 1 for P2M_Formalism_FourierDecayAlt_P_Dx2_Rad_rhoD__N_f0daa7b86989
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T05:30:44.055851+00:00
-- url     : https://prove2.me/submissions/d71fd122-4b22-446d-864b-8d308ff74d2f

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_21.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationContinuousOnInvertible
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_93.hex_11.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_UnitaryWeylNormalHolds
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_ed.hex_32.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ConjugationInvarianceEverySetting
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_7b.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelSizesJointMean
import Definitions.hex_97.hex_b2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualCovolumeChangeOfVariables
import Definitions.hex_08.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PoissonJointFirstReduction
import Definitions.hex_15.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwistedIsRealOrderLattice
import Definitions.hex_d2.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LocalConditionsAndQuotientSplitting
import Definitions.hex_83.hex_1b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PeriodLatticeFactsSplitOfGeneral
import Definitions.hex_d0.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OppositeWeylSubgroupClosed
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_d9.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixTranspose
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_c1.hex_f8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DirectionsInParabolic
import Definitions.hex_21.hex_66.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerSplit
import Definitions.hex_d2.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerPairs
import Definitions.hex_37.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerParabolicCoordinates
import Definitions.hex_3a.hex_b8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermitianFormFlagVector
import Definitions.hex_bf.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ShearMeasurability
import Definitions.hex_02.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisenbergLeviConjugationMeasure
import Definitions.hex_a0.hex_01.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerFourthCondition
import Definitions.hex_43.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WittOrthonormalBasis
import Definitions.hex_84.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Block3MulBlocks
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Theorems.hex_a0.hex_d2.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_isUnit_G
import Theorems.hex_b3.hex_37.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_upperUnipotent_mem_upperTriangular
import Theorems.hex_95.hex_f0.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_rhoD_UH
import Theorems.hex_60.hex_a2.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_rhoD_mulVec
import Theorems.hex_6a.hex_6a.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_rhoD_u
import Theorems.hex_c6.hex_16.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_ee_apply_hi
import Theorems.hex_21.hex_07.Thm_Formalism_FourierDecayAlt_P_Dx2_Rad_mem_N
import Theorems.hex_c2.hex_6f.Thm_Formalism_FourierDecayAlt_P_B2x4_herm_mulVec
import Theorems.hex_b9.hex_f4.Thm_Formalism_FourierDecayAlt_P_B2x4_herm_smul_right
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_88.hex_d6.Thm_Formalism_FourierDecayAlt_P_B2x6_herm_smul_right
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_92.hex_4f.Thm_Formalism_FourierDecayAlt_P_HermitianProjections_herm_mulVec
import Theorems.hex_f0.hex_12.Thm_Formalism_FourierDecayAlt_P_HermitianProjections_herm_smul_right
import Theorems.hex_cd.hex_53.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_smul_right
import Theorems.hex_6e.hex_4b.Thm_Formalism_FourierDecayAlt_P_unitary_group_closed
import Theorems.hex_ec.hex_32.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hinv
import Theorems.hex_fa.hex_cf.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_hinv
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
noncomputable section
open Matrix MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx2 Formalism.FourierDecayAlt.P.Dx2.Rad
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] (D : B.RealPlaceData k r Wp Wq)
  {γ : B.Mat k r} (hγ : γ ∈ B.GV k r)
  {w : Equiv.Perm (Fin (r + 1))} {d : Fin (r + 1) → ℂ} (hd : ∀ a, d a ≠ 0)
  (hZ : Zhat k r D.z D.z' γ = C2.monoP w d) (hB : w (Fin.last r) = Fin.last r)
include hγ hd hZ hB
namespace Formalism.FourierDecayAlt.P.Dx2.Rad
theorem _root_.solution (x : C2.Lstidx w → ℂ) : γ⁻¹ * rhoD γ hB d x * γ ∈ Nset k r := by
  have hG := Formalism.FourierDecayAlt.P.unitary_group_closed k r
  have hu := isUnit_G hγ
  have hinv : ∀ v, γ⁻¹ *ᵥ (γ *ᵥ v) = v := fun v => by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu, Matrix.one_mulVec]
  refine mem_N _ (hG.mul_mem _ (hG.mul_mem _ (hG.inv_mem γ hγ) _ (rhoD_UH D hγ hd hZ hB x)) γ hγ) _ (upperUnipotent_mem_upperTriangular hd x) ?_ ?_
  · intro a
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, show γ *ᵥ DF.ee k r a = uvD γ (Sum.inr a) from rfl,
      rhoD_u D hγ hd hZ hB x (Sum.inr a)]
    simp only [YD, Matrix.mulVec_sum, Matrix.mulVec_smul, yv, hinv]
  · intro j hj1 hj2 i hi
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, rhoD_mulVec D hγ hd hZ hB, Fintype.sum_sum_type]
    have hγ' : γᴴ * Hpk k r * γ = Hpk k r := hγ
    have h0 : ∀ a, herm (Hpk k r) (γ *ᵥ bvec j) (wvD γ d hB (Sum.inl a)) = 0 := by
      intro a
      simp only [wvD, B2x4.herm_smul_right, yv, B2x4.herm_mulVec, hγ']
      rw [show herm (Hpk k r) (bvec j) (DF.ee k r ((sX hB).symm a)) = 0 by
        rw [DF.herm_ee]; simp only [bvec, Pi.single_apply]; rw [if_neg]
        intro e
        have h1 := congrArg Fin.val e
        have h2 : (esI k r ((sX hB).symm a)).val = 2 * r + k - ((sX hB).symm a).val := rfl
        have := ((sX hB).symm a).isLt
        omega]
      simp
    simp only [h0, zero_smul, Finset.sum_const_zero, zero_add, Matrix.mulVec_add, hinv, Matrix.mulVec_sum,
      Matrix.mulVec_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_zero, add_zero]
    intro b _
    simp only [YD, uvD, Matrix.mulVec_sub, Matrix.mulVec_sum, Matrix.mulVec_smul, yv, hinv, Pi.sub_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ee_apply_hi _ i hi, mul_zero, Finset.sum_const_zero, sub_zero]
end Formalism.FourierDecayAlt.P.Dx2.Rad
