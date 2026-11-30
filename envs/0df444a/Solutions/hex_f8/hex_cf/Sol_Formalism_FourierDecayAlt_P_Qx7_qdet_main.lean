-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Qx7.qdet_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T03:42:50.836721+00:00
-- url     : https://prove2.me/submissions/4d981026-d09c-472c-9681-57b88fbf5117

import Definitions.hex_fe.hex_32.Def_Formalism_HermitianCurvature_StatementQ
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_33.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CmHalfIntegralGeneratorMemAlgebraicClosure
import Definitions.hex_ad.hex_ba.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentHeisenbergDecomposition
import Definitions.hex_31.hex_dd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RttUpperRelationsFromDescent
import Theorems.hex_65.hex_2a.Thm_Formalism_FourierDecayAlt_P_Qx7_rtt_entry
import Theorems.hex_c9.hex_0a.Thm_Formalism_FourierDecayAlt_P_Qx7_idempotent_mul_comm
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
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



set_option autoImplicit false
open Matrix Formalism.YangianSpanCharacter.T
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Qx7
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
open scoped ContDiff
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.Qx7
theorem _root_.solution : Formalism.FourierDecayAlt.Q.QdetFromRTT := by
  intro A _ _ QQ h Y
  have hst : ∀ a b c d, (1 : ℂ) • (QQ (Y + 1) a b * QQ Y c d - QQ Y c d * QQ (Y + 1) a b) =
      QQ (Y + 1) c b * QQ Y a d - QQ Y c b * QQ (Y + 1) a d := fun a b c d => by
    have h0 := rtt_entry QQ h Y (Y + 1) a b c d
    rwa [show Y + 1 - Y = 1 by ring] at h0
  have hts : ∀ a b c d, (-1 : ℂ) • (QQ Y a b * QQ (Y + 1) c d - QQ (Y + 1) c d * QQ Y a b) =
      QQ Y c b * QQ (Y + 1) a d - QQ (Y + 1) c b * QQ Y a d := fun a b c d => by
    have h0 := rtt_entry QQ h (Y + 1) Y a b c d
    rwa [show Y - (Y + 1) = -1 by ring] at h0
  refine ⟨QQ (Y + 1) 0 0 * QQ Y 1 1 - QQ (Y + 1) 1 0 * QQ Y 0 1, ?_, ?_, ?_⟩
  · ext c d
    fin_cases c <;> fin_cases d <;>
      simp [Formalism.YangianSpanCharacter.T.J, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
    · linear_combination (norm := (simp only [mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, smul_sub, smul_add, smul_smul]; module)) hst 0 0 1 0
    · abel
    · linear_combination (norm := (simp only [mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, smul_sub, smul_add, smul_smul]; module)) hst 0 1 1 0 + hst 0 0 1 1
    · linear_combination (norm := (simp only [mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, smul_sub, smul_add, smul_smul]; module)) hst 0 1 1 1
  · ext c a
    fin_cases c <;> fin_cases a <;>
      simp [Formalism.YangianSpanCharacter.T.J, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
    · linear_combination (norm := (simp only [mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, smul_sub, smul_add, smul_smul]; module)) hst 0 0 0 1
    · linear_combination (norm := (simp only [mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, smul_sub, smul_add, smul_smul]; module)) hst 1 0 0 1
    · linear_combination (norm := (simp only [mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, smul_sub, smul_add, smul_smul]; module)) hst 0 0 1 1
    · linear_combination (norm := (simp only [mul_sub, sub_mul, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, smul_sub, smul_add, smul_smul]; module)) hst 1 0 1 1
  · intro Y' a b
    refine idempotent_mul_comm (QQ Y') (QQ (Y + 1)) (QQ Y) (Y' - Y) hst hts (fun a b c d => ?_)
      (fun a b c d => rtt_entry QQ h Y Y' a b c d) a b
    have h0 := rtt_entry QQ h Y' (Y + 1) a b c d
    rwa [show Y + 1 - Y' = 1 - (Y' - Y) by ring] at h0
end Formalism.FourierDecayAlt.P.Qx7
