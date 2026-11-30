-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBF.Lw_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T17:08:56.776512+00:00
-- url     : https://prove2.me/submissions/7c231a4b-0640-45d4-a93a-ea1b62fe91d8

import Definitions.hex_5c.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PrStarFst
import Definitions.hex_da.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelsOfBuiltSetting
import Definitions.hex_f4.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InsertUnitMatrixZeroApply
import Theorems.hex_07.hex_12.Thm_Formalism_FourierDecayAlt_P_PBF_plusW_getElem
import Theorems.hex_ec.hex_3c.Thm_Formalism_FourierDecayAlt_P_PBF_minusW_getElem
import Theorems.hex_ed.hex_12.Thm_Formalism_FourierDecayAlt_P_PBF_positioned_getElem
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBF
open Finset Formalism.FourierDecayAlt.Wd
namespace Formalism.FourierDecayAlt.P.PBF
theorem _root_.solution (ys : List ℝ) (w : List C.Letter) :
    (Lw ys w).map dl ++ Ww ys w = (D.positionted (KB.minusW ys w)).map (castL (len_pm ys w)) := by
  apply List.ext_getElem
  · simp [Lw, Ww, D.positionted, len_pm]
    omega
  · intro i h1 h2
    have hL : (Lw ys w).length = ys.length := by simp [Lw, D.positionted, len_plusW]
    have hi : i < ys.length + w.length := by simpa [D.positionted, minusW_eq] using h2
    rw [List.getElem_map]
    rw [List.getElem_append]
    split_ifs with hc
    · rw [List.getElem_map]
      simp only [Lw, List.getElem_take, positioned_getElem, plusW_getElem, minusW_getElem, castL]
      have hc' : i < ys.length := by rwa [List.length_map, hL] at hc
      simp only [hc', dif_pos, dl, Fin.cast]
      push_cast
      rfl
    · simp only [Ww, List.getElem_drop, positioned_getElem, plusW_getElem, minusW_getElem, castL]
      have hc' : ¬ i < ys.length := by rwa [List.length_map, hL] at hc
      simp only [hc', dif_neg, not_false_eq_true, List.length_map, hL]
      have e1 : ys.length + (i - ys.length) = i := by omega
      simp only [e1, Fin.cast, hc', dif_neg, not_false_eq_true]
end Formalism.FourierDecayAlt.P.PBF
