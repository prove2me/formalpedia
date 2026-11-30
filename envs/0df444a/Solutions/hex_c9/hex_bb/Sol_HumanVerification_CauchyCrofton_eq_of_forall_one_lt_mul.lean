-- Prove2me | solution 1 for HumanVerification.CauchyCrofton.eq_of_forall_one_lt_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:39:48.783965+00:00
-- url     : https://prove2.me/submissions/e2dd270f-9167-49cd-a2c2-b07705890ac1

import Definitions.hex_b7.hex_be.Def_HumanVerification_InternalModel
import Definitions.hex_52.hex_0d.Def_NRR_Geometry_ConvexBody_PlanarPerimeterMonotonicity
import Definitions.hex_51.hex_fc.Def_NRR_Geometry_ConvexBody_PlanarPerimeterTransform
import Definitions.hex_94.hex_2e.Def_HumanVerification_CauchyCrofton_Basic
import Theorems.hex_dc.hex_9b.Thm_NRR_Geometry_ConvexBody_closure_eq
import Theorems.hex_cd.hex_d2.Thm_NRR_Geometry_ConvexBody_coe_mk
import Theorems.hex_4c.hex_6a.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_carrier
import Theorems.hex_9f.hex_19.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_id
import Theorems.hex_64.hex_64.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_symm
import Theorems.hex_ba.hex_60.Thm_NRR_Geometry_ConvexBody_imageLinearIsometryEquiv_carrier
import Theorems.hex_aa.hex_2e.Thm_NRR_Geometry_ConvexBody_mem_carrier
import Theorems.hex_81.hex_90.Thm_NRR_Geometry_ConvexBody_mem_coe
import Theorems.hex_e9.hex_a3.Thm_NRR_Geometry_ConvexBody_mem_imageLinearEquiv
import Theorems.hex_1e.hex_b5.Thm_NRR_Geometry_ConvexBody_mem_imageLinearIsometryEquiv
import Theorems.hex_3d.hex_04.Thm_NRR_Geometry_ConvexBody_mem_neg
import Theorems.hex_24.hex_54.Thm_NRR_Geometry_ConvexBody_mem_preimageLinearEquiv
import Theorems.hex_7e.hex_74.Thm_NRR_Geometry_ConvexBody_mem_scalePos
import Theorems.hex_20.hex_c2.Thm_NRR_Geometry_ConvexBody_neg_carrier
import Theorems.hex_54.hex_ae.Thm_NRR_Geometry_ConvexBody_preimageLinearEquiv_carrier
import Theorems.hex_d1.hex_97.Thm_NRR_Geometry_ConvexBody_scalePos_carrier
import Theorems.hex_58.hex_c1.Thm_NRR_Geometry_ConvexBody_scalePos_one
import Theorems.hex_3f.hex_99.Thm_NRR_Geometry_ConvexBody_supportFunction_neg_body
import Theorems.hex_c7.hex_0b.Thm_NRR_Geometry_ConvexBody_supportFunction_scalePos
import Theorems.hex_b9.hex_cb.Thm_NRR_Geometry_ConvexBody_supportFunction_smul_direction_of_nonneg
import Theorems.hex_60.hex_88.Thm_NRR_Geometry_ConvexBody_supportFunction_translate
import Theorems.hex_61.hex_b9.Thm_NRR_Geometry_ConvexBody_supportFunction_zero_direction
import Theorems.hex_e9.hex_5c.Thm_NRR_Geometry_ConvexBody_toMathlib_carrier
import Theorems.hex_a3.hex_85.Thm_NRR_Geometry_ConvexBody_widthFunction_def
import Theorems.hex_64.hex_2c.Thm_NRR_Geometry_ConvexBody_widthFunction_neg
import Theorems.hex_cc.hex_35.Thm_NRR_Geometry_ConvexBody_widthFunction_scalePos_body
import Theorems.hex_44.hex_25.Thm_NRR_Geometry_ConvexBody_widthFunction_translate
import Theorems.hex_49.hex_5e.Thm_NRR_Geometry_ConvexBody_widthFunction_zero
import Theorems.hex_95.hex_d4.Thm_NRR_Geometry_circleVec_one_coord
import Theorems.hex_4f.hex_5c.Thm_NRR_Geometry_circleVec_zero_coord
import Theorems.hex_3a.hex_41.Thm_NRR_Geometry_norm_circleVec
import Theorems.hex_e0.hex_0c.Thm_NRR_Geometry_planarPerimeter_neg
import Theorems.hex_06.hex_e3.Thm_NRR_Geometry_planarPerimeter_scalePos
import Theorems.hex_60.hex_60.Thm_NRR_Geometry_planarPerimeter_translate
import Theorems.hex_b2.hex_a7.Thm_NRR_Geometry_widthFunction_neg_body
import Theorems.hex_dd.hex_09.Thm_NRR_HumanExport_ConvexFigureModel_carrier_ofBody_apply
import Theorems.hex_28.hex_61.Thm_NRR_HumanExport_ConvexFigureModel_toBody_carrier
import Theorems.hex_a8.hex_8f.Thm_NRR_SolidConvexBody_coe_ofConvexBody
import Theorems.hex_03.hex_01.Thm_NRR_ZeroSum_smul_def
attribute [local simp] NRR.Geometry.ConvexBody.closure_eq
attribute [local simp] NRR.Geometry.ConvexBody.coe_mk
attribute [local simp] NRR.Geometry.ConvexBody.imageLinearEquiv_carrier
attribute [local simp] NRR.Geometry.ConvexBody.imageLinearEquiv_id
attribute [local simp] NRR.Geometry.ConvexBody.imageLinearEquiv_symm
attribute [local simp] NRR.Geometry.ConvexBody.imageLinearIsometryEquiv_carrier
attribute [local simp] NRR.Geometry.ConvexBody.mem_carrier
attribute [local simp] NRR.Geometry.ConvexBody.mem_coe
attribute [local simp] NRR.Geometry.ConvexBody.mem_imageLinearEquiv
attribute [local simp] NRR.Geometry.ConvexBody.mem_imageLinearIsometryEquiv
attribute [local simp] NRR.Geometry.ConvexBody.mem_neg
attribute [local simp] NRR.Geometry.ConvexBody.mem_preimageLinearEquiv
attribute [local simp] NRR.Geometry.ConvexBody.mem_scalePos
attribute [local simp] NRR.Geometry.ConvexBody.neg_carrier
attribute [local simp] NRR.Geometry.ConvexBody.preimageLinearEquiv_carrier
attribute [local simp] NRR.Geometry.ConvexBody.scalePos_carrier
attribute [local simp] NRR.Geometry.ConvexBody.scalePos_one
attribute [local simp] NRR.Geometry.ConvexBody.supportFunction_neg_body
attribute [local simp] NRR.Geometry.ConvexBody.supportFunction_scalePos
attribute [local simp] NRR.Geometry.ConvexBody.supportFunction_smul_direction_of_nonneg
attribute [local simp] NRR.Geometry.ConvexBody.supportFunction_translate
attribute [local simp] NRR.Geometry.ConvexBody.supportFunction_zero_direction
attribute [local simp] NRR.Geometry.ConvexBody.toMathlib_carrier
attribute [local simp] NRR.Geometry.ConvexBody.widthFunction_def
attribute [local simp] NRR.Geometry.ConvexBody.widthFunction_neg
attribute [local simp] NRR.Geometry.ConvexBody.widthFunction_scalePos_body
attribute [local simp] NRR.Geometry.ConvexBody.widthFunction_translate
attribute [local simp] NRR.Geometry.ConvexBody.widthFunction_zero
attribute [local simp] NRR.Geometry.circleVec_one_coord
attribute [local simp] NRR.Geometry.circleVec_zero_coord
attribute [local simp] NRR.Geometry.norm_circleVec
attribute [local simp] NRR.Geometry.planarPerimeter_neg
attribute [local simp] NRR.Geometry.planarPerimeter_scalePos
attribute [local simp] NRR.Geometry.planarPerimeter_translate
attribute [local simp] NRR.Geometry.widthFunction_neg_body
attribute [local simp] NRR.HumanExport.ConvexFigureModel.carrier_ofBody_apply
attribute [local simp] NRR.HumanExport.ConvexFigureModel.toBody_carrier
attribute [local simp] NRR.SolidConvexBody.coe_ofConvexBody
attribute [local simp] NRR.ZeroSum.smul_def


section
open Set MeasureTheory
open scoped ENNReal NNReal Pointwise
noncomputable section
namespace HumanVerification.CauchyCrofton
private theorem real_le_of_forall_one_lt_mul {A B : ℝ} (hB : 0 ≤ B)
    (h : ∀ r : ℝ, 1 < r → A ≤ r * B) : A ≤ B := by
  rcases eq_or_lt_of_le hB with hB0 | hB0
  · have h2 := h 2 (by norm_num)
    nlinarith
  · by_contra hlt
    push Not at hlt
    have hone : 1 < A / B := (one_lt_div hB0).2 hlt
    have hr : 1 < (A / B + 1) / 2 := by
      rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 2)]
      linarith
    have hle := h _ hr
    have h2 : (A / B + 1) / 2 * B < A := by
      rw [div_mul_eq_mul_div, add_mul, div_mul_cancel₀ _ hB0.ne']
      linarith
    linarith
end HumanVerification.CauchyCrofton
end
end

set_option autoImplicit true
open Set MeasureTheory
open scoped ENNReal NNReal Pointwise
noncomputable section
open HumanVerification HumanVerification.CauchyCrofton
namespace HumanVerification.CauchyCrofton
theorem _root_.solution
    {a b : ENNReal} (ha : a ≠ ⊤) (hb : b ≠ ⊤)
    (hab : ∀ r : ℝ, 1 < r → a ≤ ENNReal.ofReal r * b)
    (hba : ∀ r : ℝ, 1 < r → b ≤ ENNReal.ofReal r * a) : a = b := by
  apply (ENNReal.toReal_eq_toReal_iff' ha hb).mp
  refine le_antisymm ?_ ?_
  · refine real_le_of_forall_one_lt_mul ENNReal.toReal_nonneg (fun r hr => ?_)
    have h := ENNReal.toReal_mono (by
      simp [ENNReal.mul_eq_top, hb, ENNReal.ofReal_ne_top]) (hab r hr)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_trans zero_le_one hr.le)] at h
  · refine real_le_of_forall_one_lt_mul ENNReal.toReal_nonneg (fun r hr => ?_)
    have h := ENNReal.toReal_mono (by
      simp [ENNReal.mul_eq_top, ha, ENNReal.ofReal_ne_top]) (hba r hr)
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (le_trans zero_le_one hr.le)] at h
end HumanVerification.CauchyCrofton
