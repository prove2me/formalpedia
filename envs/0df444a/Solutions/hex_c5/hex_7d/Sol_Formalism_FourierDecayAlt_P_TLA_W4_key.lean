-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TLA.W4.key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:03:44.613988+00:00
-- url     : https://prove2.me/submissions/d37c2ab7-3c52-448e-944a-c18a5ef35ffe

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_5d.hex_b2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ReflectionTransposeEntriesMem
import Definitions.hex_5c.hex_59.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PairOperatorCommute
import Definitions.hex_ef.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftMatrixTransferConjTransposeCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_4c.hex_f9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MatrixUnitZeroZeroEqInsert
import Theorems.hex_c1.hex_8e.Thm_Formalism_FourierDecayAlt_P_TLA_W4_column_first_insert_matrix_unit
import Theorems.hex_6a.hex_7b.Thm_Formalism_FourierDecayAlt_P_TLA_W4_matrix_unit_zero_zero_eq_insert
import Theorems.hex_98.hex_66.Thm_Formalism_FourierDecayAlt_P_TLA_W4_sum_col
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_c8.hex_c9.Thm_Formalism_FourierDecayAlt_P_Fr10_freeOf2_mul
import Theorems.hex_7a.hex_7f.Thm_Formalism_FourierDecayAlt_P_Fr4_freeOf2_lift
import Theorems.hex_2d.hex_13.Thm_Formalism_FourierDecayAlt_P_Fr4_freeOf2_mul
import Theorems.hex_4e.hex_a8.Thm_Formalism_FourierDecayAlt_P_Fr7_freeOf2_mul
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_28.hex_2c.Thm_Formalism_FourierDecayAlt_P_Wd10_freeOf2_mul
import Theorems.hex_dc.hex_40.Thm_Formalism_FourierDecayAlt_P_Wd11_freeOf2_lift
import Theorems.hex_50.hex_eb.Thm_Formalism_FourierDecayAlt_P_Wd11_freeOf2_mul
import Theorems.hex_de.hex_2c.Thm_Formalism_FourierDecayAlt_P_Wd4_freeOf2_mul
import Theorems.hex_3a.hex_08.Thm_Formalism_FourierDecayAlt_P_Wd5_freeOf2_lift
import Theorems.hex_46.hex_54.Thm_Formalism_FourierDecayAlt_P_Wd5_freeOf2_mul
import Theorems.hex_94.hex_15.Thm_Formalism_FourierDecayAlt_P_Wd7_freeOf2_lift
import Theorems.hex_44.hex_4a.Thm_Formalism_FourierDecayAlt_P_Wd7_freeOf2_mul
import Theorems.hex_42.hex_fa.Thm_Formalism_FourierDecayAlt_P_Wd9_freeOf2_mul
import Theorems.hex_a4.hex_90.Thm_Formalism_FourierDecayAlt_P_position_insertion_mul_compat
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLA Formalism.FourierDecayAlt.P.TLA.W4
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.TL Formalism.FourierDecayAlt.P.Fr4
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S] {r : ℕ}
namespace Formalism.FourierDecayAlt.P.TLA.W4
theorem _root_.solution {a : S} {M : M2 (SlopeTestRemainingChoices S A)} {F G0 : SlopeTestRemainingChoices S A} (T : M2 A) (hM : FreeOf2 a M) (hG : FreeOf a (F * G0))
    (hFV : Commute F (ins a (lift0 T))) (col : Fin 2 → SlopeTestRemainingChoices S A) (h0 : (M * (lift0 T : M2 (SlopeTestRemainingChoices S A))) 0 0 = col 0)
    (h1 : (M * (lift0 T : M2 (SlopeTestRemainingChoices S A))) 1 0 = col 1) (e : Ix S) :
    (ins a M * F * (ins a (lift0 T) * G0)) e e1 = ((∑ i : Fin 2, (eU a i 0 : SlopeTestRemainingChoices S A) * col i) * (F * G0)) e e1 := by
  have hMT : FreeOf2 a (M * lift0 T) := freeOf2_mul hM (freeOf2_lift a T)
  have e2 : ins a M * F * (ins a (lift0 T) * G0) = ins a (M * lift0 T) * (F * G0) := by
    rw [Formalism.FourierDecayAlt.P.position_insertion_mul_compat ℂ A S a _ _ hM]
    rw [mul_assoc, ← mul_assoc F, hFV.eq]
    simp only [mul_assoc]
  have e3 : M * (lift0 T : M2 (SlopeTestRemainingChoices S A)) * !![1, 0; 0, 0] = !![col 0, 0; col 1, 0] := by
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using h0
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
    · simpa [Matrix.mul_apply, Fin.sum_univ_two] using h1
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
  rw [e2, column_first_insert_matrix_unit _ _ hG, matrix_unit_zero_zero_eq_insert, ← Formalism.FourierDecayAlt.P.position_insertion_mul_compat ℂ A S a _ _ hMT, sum_col, e3]
end Formalism.FourierDecayAlt.P.TLA.W4
