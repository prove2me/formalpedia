-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.supportFunction_imageLinearEquiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:56:59.111004+00:00
-- url     : https://prove2.me/submissions/2e71c929-f0b3-4dd4-bb9e-9ef9813e224d

import Definitions.hex_5e.hex_c5.Def_NRR_Geometry_ConvexBody_SupportFunction
import Definitions.hex_18.hex_d4.Def_NRR_Geometry_ConvexBody_AffineOps
import Definitions.hex_78.hex_ea.Def_NRR_Geometry_ConvexBody_LinearImage
import Definitions.hex_07.hex_e9.Def_NRR_Geometry_ConvexBody_SupportFunctionBasic
import Theorems.hex_b9.hex_cb.Thm_NRR_Geometry_ConvexBody_supportFunction_smul_direction_of_nonneg
import Theorems.hex_60.hex_88.Thm_NRR_Geometry_ConvexBody_supportFunction_translate
import Theorems.hex_c7.hex_0b.Thm_NRR_Geometry_ConvexBody_supportFunction_scalePos
import Theorems.hex_dc.hex_9b.Thm_NRR_Geometry_ConvexBody_closure_eq
import Theorems.hex_cd.hex_d2.Thm_NRR_Geometry_ConvexBody_coe_mk
import Theorems.hex_c3.hex_b5.Thm_NRR_Geometry_ConvexBody_exists_supportPoint
import Theorems.hex_4c.hex_6a.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_carrier
import Theorems.hex_9f.hex_19.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_id
import Theorems.hex_64.hex_64.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_symm
import Theorems.hex_93.hex_a8.Thm_NRR_Geometry_ConvexBody_inner_le_supportFunction
import Theorems.hex_aa.hex_2e.Thm_NRR_Geometry_ConvexBody_mem_carrier
import Theorems.hex_81.hex_90.Thm_NRR_Geometry_ConvexBody_mem_coe
import Theorems.hex_e9.hex_a3.Thm_NRR_Geometry_ConvexBody_mem_imageLinearEquiv
import Theorems.hex_24.hex_54.Thm_NRR_Geometry_ConvexBody_mem_preimageLinearEquiv
import Theorems.hex_7e.hex_74.Thm_NRR_Geometry_ConvexBody_mem_scalePos
import Theorems.hex_54.hex_ae.Thm_NRR_Geometry_ConvexBody_preimageLinearEquiv_carrier
import Theorems.hex_d1.hex_97.Thm_NRR_Geometry_ConvexBody_scalePos_carrier
import Theorems.hex_58.hex_c1.Thm_NRR_Geometry_ConvexBody_scalePos_one
import Theorems.hex_23.hex_57.Thm_NRR_Geometry_ConvexBody_supportFunction_le
import Theorems.hex_61.hex_b9.Thm_NRR_Geometry_ConvexBody_supportFunction_zero_direction
attribute [local simp] NRR.Geometry.ConvexBody.closure_eq
attribute [local simp] NRR.Geometry.ConvexBody.coe_mk
attribute [local simp] NRR.Geometry.ConvexBody.imageLinearEquiv_carrier
attribute [local simp] NRR.Geometry.ConvexBody.imageLinearEquiv_id
attribute [local simp] NRR.Geometry.ConvexBody.imageLinearEquiv_symm
attribute [local simp] NRR.Geometry.ConvexBody.mem_carrier
attribute [local simp] NRR.Geometry.ConvexBody.mem_coe
attribute [local simp] NRR.Geometry.ConvexBody.mem_imageLinearEquiv
attribute [local simp] NRR.Geometry.ConvexBody.mem_preimageLinearEquiv
attribute [local simp] NRR.Geometry.ConvexBody.mem_scalePos
attribute [local simp] NRR.Geometry.ConvexBody.preimageLinearEquiv_carrier
attribute [local simp] NRR.Geometry.ConvexBody.scalePos_carrier
attribute [local simp] NRR.Geometry.ConvexBody.scalePos_one
attribute [local simp] NRR.Geometry.ConvexBody.supportFunction_zero_direction


attribute [local simp] NRR.Geometry.ConvexBody.supportFunction_smul_direction_of_nonneg
attribute [local simp] NRR.Geometry.ConvexBody.supportFunction_translate
attribute [local simp] NRR.Geometry.ConvexBody.supportFunction_scalePos

set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
namespace NRR.Geometry.ConvexBody
theorem _root_.solution
    [CompleteSpace E] [CompleteSpace F]
    (K : ConvexBody E) (e : E ≃L[ℝ] F) (u : F) :
    supportFunction (K.imageLinearEquiv e) u =
      supportFunction K (ContinuousLinearMap.adjoint (e : E →L[ℝ] F) u) := by
  have key : ∀ x : E, (inner ℝ (e x) u : ℝ)
      = inner ℝ x (ContinuousLinearMap.adjoint (e : E →L[ℝ] F) u) := by
    intro x
    rw [ContinuousLinearMap.adjoint_inner_right]; simp [ContinuousLinearEquiv.coe_coe]
  apply le_antisymm
  · apply (K.imageLinearEquiv e).supportFunction_le
    intro y hy
    rw [mem_imageLinearEquiv] at hy
    have hthis : (inner ℝ y u : ℝ)
        = inner ℝ (e.symm y) (ContinuousLinearMap.adjoint (e : E →L[ℝ] F) u) := by
      rw [← key (e.symm y)]; simp
    rw [hthis]
    exact K.inner_le_supportFunction hy
  · obtain ⟨x, hx, hxeq⟩ :=
      K.exists_supportPoint (ContinuousLinearMap.adjoint (e : E →L[ℝ] F) u)
    have hmem : e x ∈ (K.imageLinearEquiv e : Set F) := by
      rw [mem_imageLinearEquiv]; simpa using hx
    calc supportFunction K (ContinuousLinearMap.adjoint (e : E →L[ℝ] F) u)
        = (inner ℝ x (ContinuousLinearMap.adjoint (e : E →L[ℝ] F) u) : ℝ) := hxeq.symm
      _ = (inner ℝ (e x) u : ℝ) := (key x).symm
      _ ≤ supportFunction (K.imageLinearEquiv e) u :=
          (K.imageLinearEquiv e).inner_le_supportFunction hmem
end NRR.Geometry.ConvexBody
