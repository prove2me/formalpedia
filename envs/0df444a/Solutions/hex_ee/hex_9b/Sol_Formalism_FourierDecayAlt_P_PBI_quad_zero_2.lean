-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.PBI.quad_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T05:28:36.737865+00:00
-- url     : https://prove2.me/submissions/c5640ba7-926d-4758-af37-a21a3fea29ea

import Definitions.hex_9b.hex_43.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HcoSmulRight
import Definitions.hex_fb.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SqrtDivMulEqSqrtMul
import Theorems.hex_ad.hex_cd.Thm_Formalism_FourierDecayAlt_P_PBI_kap_last
import Theorems.hex_33.hex_5a.Thm_Formalism_FourierDecayAlt_P_PBI_sum_kap_al
import Theorems.hex_50.hex_8c.Thm_Formalism_FourierDecayAlt_P_PBI_sum_kap_be
import Theorems.hex_bb.hex_76.Thm_Formalism_FourierDecayAlt_P_PBI_ph_conj
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_62.hex_16.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_sum
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_a5.hex_f4.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hsq
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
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
open Finset Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
noncomputable section
variable {r : ℕ} (T T' : ℝ) (Zm : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ)
namespace Formalism.FourierDecayAlt.P.PBI
theorem _root_.solution (hT : 0 < T) (hT' : 0 < T') (hdet : Zm.det ≠ 0) (hG : 0 < gPoly (T * T') Zm) :
    ∑ d, ∑ e, conj (kap Zm d) * Rm T T' Zm d e * kap Zm e = 0 := by
  set k := kap Zm with hkdef
  have key : ∀ u : Fin (r + 1) → ℂ, ∑ d, ∑ e, conj (k d) * (u e * conj (u d)) * k e =
      (∑ e, k e * u e) * conj (∑ d, k d * u d) := by
    intro u
    rw [map_sum, Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => ?_))
    rw [map_mul]
    ring
  have hA : ∑ d, ∑ e, conj (k d) * Ap T' e d * k e = -((T' : ℝ) : ℂ) * (conj (k (Fin.last r)) * k (Fin.last r)) := by
    rw [Fintype.sum_eq_single (Fin.last r)]
    · rw [Fintype.sum_eq_single (Fin.last r)]
      · simp only [Ap, and_self, if_true]
        ring
      · intro e he
        simp [Ap, he]
    · intro d hd
      refine Finset.sum_eq_zero (fun e _ => ?_)
      simp [Ap, hd]
  have hB : ∑ d, ∑ e, conj (k d) * Heta T T' Zm e d * k e =
      -((T' : ℝ) : ℂ) * ((∑ e, k e * al T T' Zm e) * conj (∑ d, k d * al T T' Zm d)) +
        (∑ e, k e * be T T' Zm e) * conj (∑ d, k d * be T T' Zm d) := by
    rw [← key, ← key, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    unfold Heta
    ring
  have hsplit : ∑ d, ∑ e, conj (k d) * Rm T T' Zm d e * k e =
      ∑ d, ∑ e, conj (k d) * Ap T' e d * k e - ∑ d, ∑ e, conj (k d) * Heta T T' Zm e d * k e := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun e _ => ?_)
    simp only [Rm, Matrix.of_apply]
    ring
  have hal := sum_kap_al T T' Zm hT hT'
  have hbe := sum_kap_be T T' Zm hdet
  have hph := ph_conj Zm hdet
  have hkl : k (Fin.last r) = (Zm.submatrix Fin.castSucc Fin.castSucc).det := kap_last Zm
  have hsq : ((Real.sqrt (T * T') : ℝ) : ℂ) * ((Real.sqrt (T * T') : ℝ) : ℂ) = ((T * T' : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (mul_pos hT hT').le]
  have hg : ((sGT T T' Zm : ℝ) : ℂ) * ((sGT T T' Zm : ℝ) : ℂ) = ((gPoly (T * T') Zm / T : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, sGT, Real.mul_self_sqrt (div_pos hG hT).le]
  have hs0 : ((Real.sqrt (T * T') : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (mul_pos hT hT')).ne'
  have hT0 : ((T : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have hT'0 : ((T' : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hT'.ne'
  rw [hsplit, hA, hB, hal, hbe, hkl]
  simp only [map_mul, map_div₀, map_neg, Complex.conj_ofReal]
  have e1 : (Zm.submatrix Fin.castSucc Fin.castSucc).det * conj (Zm.submatrix Fin.castSucc Fin.castSucc).det =
      ((Complex.normSq (Zm.submatrix Fin.castSucc Fin.castSucc).det : ℝ) : ℂ) := Complex.mul_conj _
  have e2 : Zm.det * conj Zm.det = ((Complex.normSq Zm.det : ℝ) : ℂ) := Complex.mul_conj _
  have e3 : conj (Zm.submatrix Fin.castSucc Fin.castSucc).det * (Zm.submatrix Fin.castSucc Fin.castSucc).det =
      ((Complex.normSq (Zm.submatrix Fin.castSucc Fin.castSucc).det : ℝ) : ℂ) := by
    rw [mul_comm]; exact e1
  unfold gPoly at hg
  push_cast at hg hsq e1 e2 e3
  rw [e3]
  have eA : -Zm.det / ((Real.sqrt (T * T') : ℝ) : ℂ) * (-conj Zm.det / ((Real.sqrt (T * T') : ℝ) : ℂ)) =
      ((Complex.normSq Zm.det : ℝ) : ℂ) / ((T : ℂ) * (T' : ℂ)) := by
    rw [show -Zm.det / ((Real.sqrt (T * T') : ℝ) : ℂ) * (-conj Zm.det / ((Real.sqrt (T * T') : ℝ) : ℂ)) =
      (Zm.det * conj Zm.det) / (((Real.sqrt (T * T') : ℝ) : ℂ) * ((Real.sqrt (T * T') : ℝ) : ℂ)) by ring,
      e2, hsq]
  have eB : ((sGT T T' Zm : ℝ) : ℂ) * ph Zm * (((sGT T T' Zm : ℝ) : ℂ) * conj (ph Zm)) =
      (((sGT T T' Zm : ℝ) : ℂ) * ((sGT T T' Zm : ℝ) : ℂ)) * (ph Zm * conj (ph Zm)) := by ring
  rw [eA, eB, hph, hg, mul_one]
  field_simp
  ring
end Formalism.FourierDecayAlt.P.PBI
