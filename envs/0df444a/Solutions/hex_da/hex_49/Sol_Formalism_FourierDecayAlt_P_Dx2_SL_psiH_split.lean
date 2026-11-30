-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Dx2.SL.psiH_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:30:57.307704+00:00
-- url     : https://prove2.me/submissions/bc88aedf-9413-4059-9913-000d428cba31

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
import Theorems.hex_12.hex_be.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_psi_add
import Theorems.hex_be.hex_c7.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_subS_one
import Theorems.hex_a9.hex_68.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_supS_superSum
import Theorems.hex_8c.hex_67.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_cornerA_zero
import Theorems.hex_51.hex_49.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_cornerB_zero
import Theorems.hex_9f.hex_85.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_conj_split
import Theorems.hex_67.hex_31.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_upper_fact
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
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_a8.hex_95.Thm_Formalism_FourierDecayAlt_P_Ux2_upper_iff
import Theorems.hex_71.hex_53.Thm_Formalism_FourierDecayAlt_P_Ux2_upper_uni
import Theorems.hex_c9.hex_af.Thm_Formalism_FourierDecayAlt_P_character_on_blocks
import Theorems.hex_88.hex_de.Thm_Formalism_FourierDecayAlt_P_low_weight_specialisation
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx2 Formalism.FourierDecayAlt.P.Dx2.SL
variable {ph n : ℕ}
variable (σ : Equiv.Perm (Fin ph))
namespace Formalism.FourierDecayAlt.P.Dx2.SL
theorem _root_.solution (β : ℂ) (a0 : Fin 0 → Fin (ph + (n + 1)) → ℂ) (b0 : Fin (ph + (n + 1)) → Fin 0 → ℂ)
    (v : U.LW (sigP (n := n) σ) → ℂ) (u : G.UT (ph + (n + 1)) → ℂ) :
    U.psiH (s := 0) β (sigP σ) ((a0, b0), (v, u)) =
      U.psiH (s := n + 1) β σ ((Matrix.of.symm (aN σ v), Matrix.of.symm (bN u)), (v1 σ v, u1 u)) *
        G.psi β (G.superSum (G.upper (u2 u))) := by
  unfold U.psiH
  simp only
  rw [← psi_add, conj_split, upper_fact, cornerA_zero, cornerB_zero]
  have hlow := ((Formalism.FourierDecayAlt.P.low_weight_specialisation ph σ (U.lowW σ (v1 σ v))).mpr ⟨v1 σ v, rfl⟩)
  have huh : G.IsUpperUni (G.upper (u1 u)) := (Ux2.upper_iff _).mpr (Ux2.upper_uni _)
  have hu2 : G.IsUpperUni (G.upper (u2 u)) := (Ux2.upper_iff _).mpr (Ux2.upper_uni _)
  have h1 : G.IsLowerUni (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
    refine ⟨fun i => by simp, fun i j h => ?_⟩
    rw [Matrix.transpose_one, Matrix.one_apply_ne (ne_of_lt h).symm]
  obtain ⟨cA, cB⟩ := Formalism.FourierDecayAlt.P.character_on_blocks ph (n + 1) (Matrix.of.symm (aN σ v)) (Matrix.of.symm (bN u))
    (U.wP σ * U.lowW σ (v1 σ v) * (U.wP σ)⁻¹) (G.upper (u1 u)) 1 (G.upper (u2 u)) hlow.2 h1 huh hu2
  rw [cA, cB, subS_one, supS_superSum]
  congr 1
  ring
end Formalism.FourierDecayAlt.P.Dx2.SL
