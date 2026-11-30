-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.supportFunction_scalePos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:13:41.913853+00:00
-- url     : https://prove2.me/submissions/47a89b59-8758-48b8-852c-a52f15c6d11e

import Definitions.hex_5e.hex_c5.Def_NRR_Geometry_ConvexBody_SupportFunction
import Definitions.hex_18.hex_d4.Def_NRR_Geometry_ConvexBody_AffineOps
import Definitions.hex_78.hex_ea.Def_NRR_Geometry_ConvexBody_LinearImage
import Definitions.hex_07.hex_e9.Def_NRR_Geometry_ConvexBody_SupportFunctionBasic
import Theorems.hex_c3.hex_b5.Thm_NRR_Geometry_ConvexBody_exists_supportPoint
import Theorems.hex_93.hex_a8.Thm_NRR_Geometry_ConvexBody_inner_le_supportFunction
import Theorems.hex_7e.hex_74.Thm_NRR_Geometry_ConvexBody_mem_scalePos
import Theorems.hex_23.hex_57.Thm_NRR_Geometry_ConvexBody_supportFunction_le
attribute [local simp] NRR.Geometry.ConvexBody.mem_scalePos



set_option autoImplicit true
open NRR NRR.Geometry
open NRR.Geometry.ConvexBody
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
namespace NRR.Geometry.ConvexBody
theorem _root_.solution
    (K : ConvexBody E) {r : ℝ} (hr : 0 < r) (u : E) :
    supportFunction (K.scalePos r hr) u =
      r * supportFunction K u := by
  apply le_antisymm
  · apply (K.scalePos r hr).supportFunction_le
    intro y hy
    rw [mem_scalePos] at hy
    have hy' : y = r • (r⁻¹ • y) := by
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    rw [hy', real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (K.inner_le_supportFunction hy) hr.le
  · obtain ⟨x, hx, hxeq⟩ := K.exists_supportPoint u
    have hmem : r • x ∈ (K.scalePos r hr : Set E) := by
      rw [mem_scalePos, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]; exact hx
    calc r * supportFunction K u = r * (inner ℝ x u : ℝ) := by rw [hxeq]
      _ = (inner ℝ (r • x) u : ℝ) := by rw [real_inner_smul_left]
      _ ≤ supportFunction (K.scalePos r hr) u :=
          (K.scalePos r hr).inner_le_supportFunction hmem
end NRR.Geometry.ConvexBody
