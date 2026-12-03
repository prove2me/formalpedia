-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.JCTx5.haar_glev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T05:31:09.954306+00:00
-- url     : https://prove2.me/submissions/2602a6cd-e903-448a-b3c4-3345628f3c1e

import Definitions.hex_8b.hex_5d.Def_Formalism_HermitianCurvature_StatementJCT
import Definitions.hex_9a.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvariantOperatorUnderJacquet
import Definitions.hex_f5.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QNFAsm
import Definitions.hex_83.hex_2b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelTransfer_SecondCapelliMinorLevel
import Definitions.hex_d0.hex_2f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelLiftBasics_LevelGroupUnitaryHermitian
import Definitions.hex_4f.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelImageArithmetic_GlevImageOf
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Theorems.hex_82.hex_54.Thm_Formalism_FourierDecayAlt_P_JCTx5_continuous_embL
import Theorems.hex_87.hex_fc.Thm_Formalism_FourierDecayAlt_P_JCTx5_continuous_projL
import Theorems.hex_b7.hex_00.Thm_Formalism_FourierDecayAlt_P_JCTx5_projL_embL
import Theorems.hex_84.hex_63.Thm_Formalism_FourierDecayAlt_P_JCTx5_glev_measurable
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_c7.hex_aa.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_left
import Theorems.hex_b4.hex_e9.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_right
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_a3.hex_2e.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_mp
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_2f.hex_83.Thm_PI_QnLevBasicsW_level_group_homomorphism
import Theorems.hex_2b.hex_a1.Thm_PI_QnLevBasicsW_level_group_unitary_hermitian
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_54.hex_04.Thm_QnGlevImageW_glevImage_of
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
open Matrix MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.JCTx5
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r' : ℕ}
namespace Formalism.FourierDecayAlt.P.JCTx5
theorem _root_.solution (μ0 : Measure (Mt k 0)) (h0 : Formalism.FourierDecayAlt.B.IsHaarOn (Formalism.FourierDecayAlt.B.GV k 0) μ0) :
    Formalism.FourierDecayAlt.B.IsHaarOn (Glev k r' (Fin.last r')) (μ0.map (embL k r')) := by
  have hU : Glev k r' (Fin.last r') = ιLev k r' 0 '' UH (Hpk k 0) :=
    QnGlevImageW.glevImage_of PI.QnLevBasicsW.level_group_homomorphism PI.QnLevBasicsW.level_group_unitary_hermitian k r' 0
  have hm : Measurable (embL k r') := continuous_embL.measurable
  have hhom := PI.QnLevBasicsW.level_group_homomorphism k r' 0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine (Measure.map_apply hm (glev_measurable k r' (Fin.last r')).compl).trans ?_
    apply measure_mono_null _ h0.conc
    intro x hx hxG
    apply hx
    rw [hU]; exact ⟨x, hxG, rfl⟩
  · intro a ha
    rw [hU] at ha
    obtain ⟨a0, ha0, rfl⟩ := ha
    have hl : Measurable (lmulM (k := k) (r := r') (ιLev k r' 0 a0)) :=
      Continuous.measurable (by unfold lmulM; exact continuous_const.matrix_mul continuous_id)
    have hl0 : Measurable (lmulM (k := k) (r := 0) a0) :=
      Continuous.measurable (by unfold lmulM; exact continuous_const.matrix_mul continuous_id)
    rw [Measure.map_map hl hm]
    have e : lmulM (ιLev k r' 0 a0) ∘ embL k r' = embL k r' ∘ lmulM a0 := by
      funext x; simp only [Function.comp_apply, lmulM, embL]; rw [hhom.2]; rfl
    rw [e, ← Measure.map_map hm hl0, h0.left a0 ha0]
  · intro a ha
    rw [hU] at ha
    obtain ⟨a0, ha0, rfl⟩ := ha
    have hl : Measurable (Formalism.FourierDecayAlt.B.rmulF (n := 2 * r' + k + 1) (ιLev k r' 0 a0)) :=
      Continuous.measurable (by unfold Formalism.FourierDecayAlt.B.rmulF; exact continuous_id.matrix_mul continuous_const)
    have hl0 : Measurable (Formalism.FourierDecayAlt.B.rmulF (n := 2 * 0 + k + 1) a0) :=
      Continuous.measurable (by unfold Formalism.FourierDecayAlt.B.rmulF; exact continuous_id.matrix_mul continuous_const)
    rw [Measure.map_map hl hm]
    have e : Formalism.FourierDecayAlt.B.rmulF (ιLev k r' 0 a0) ∘ embL k r' = embL k r' ∘ Formalism.FourierDecayAlt.B.rmulF a0 := by
      funext x; simp only [Function.comp_apply, Formalism.FourierDecayAlt.B.rmulF, embL]; rw [hhom.2]; rfl
    rw [e, ← Measure.map_map hm hl0, h0.right a0 ha0]
  · intro K hK
    rw [Measure.map_apply hm hK.isClosed.measurableSet]
    refine lt_of_le_of_lt (measure_mono ?_) (h0.finite_compact _ (hK.image continuous_projL))
    intro x hx
    exact ⟨embL k r' x, hx, projL_embL x⟩
  · intro h
    exact h0.ne_zero ((Measure.map_eq_zero_iff hm.aemeasurable).mp h)
end Formalism.FourierDecayAlt.P.JCTx5
