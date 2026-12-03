-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.PBI.pco_ysco
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T07:51:22.146443+00:00
-- url     : https://prove2.me/submissions/48a13db5-7bcc-4b4e-82b7-156b4b6dd019

import Definitions.hex_fb.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SqrtDivMulEqSqrtMul
import Definitions.hex_26.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffAtSecondCoordinate
import Definitions.hex_31.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsMeasurableSection
import Theorems.hex_8a.hex_26.Thm_Formalism_FourierDecayAlt_P_PBI_xco_ysco
import Theorems.hex_f3.hex_4b.Thm_Formalism_FourierDecayAlt_P_PBI_ysco_ysco
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_55.hex_ba.Thm_Formalism_FourierDecayAlt_P_PBI_hco_add_left
import Theorems.hex_5a.hex_9d.Thm_Formalism_FourierDecayAlt_P_PBI_hco_smul_left
import Theorems.hex_7b.hex_9f.Thm_Formalism_FourierDecayAlt_P_PBI_hco_sub_left
import Theorems.hex_90.hex_f6.Thm_Formalism_FourierDecayAlt_P_PBI_hco_sum_left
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBI
open Finset Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.Dx2.DF
open scoped ComplexConjugate
noncomputable section
variable {r : ℕ} (T T' : ℝ) (Zm : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
namespace Formalism.FourierDecayAlt.P.PBI
theorem _root_.solution (hT : 0 < T) (hT' : 0 < T') (hdet : Zm.det ≠ 0) (hG : 0 < gPoly (T * T') Zm) (e : Fin r) :
    hco T' (pco T T' Zm) (ysco T T' Zm e) = 0 := by
  simp only [pco, hco_add_left, hco_sub_left, hco_smul_left, hco_sum_left, xco_ysco T T' Zm hT hT' hdet hG,
    ysco_ysco T T' Zm hT hT' hdet hG, mul_zero, Finset.sum_const_zero, sub_zero, mul_ite, mul_one,
    Fin.castSucc_inj, Finset.sum_ite_eq, Finset.mem_univ, if_true, if_false, add_zero]
  simp [Fin.castSucc_ne_last, eq_comm]
end Formalism.FourierDecayAlt.P.PBI
