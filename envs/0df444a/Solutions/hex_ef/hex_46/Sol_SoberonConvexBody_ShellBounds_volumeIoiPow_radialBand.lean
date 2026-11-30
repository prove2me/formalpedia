-- Prove2me | solution 1 for SoberonConvexBody.ShellBounds.volumeIoiPow_radialBand
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:51:53.62119+00:00
-- url     : https://prove2.me/submissions/1260e317-b8d3-4617-b355-133dc95f49ca

import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore
import Definitions.hex_f1.hex_2e.Def_SoberonConvexBody_SphereBounds
import Definitions.hex_a9.hex_ca.Def_SoberonConvexBody_ShellBounds
import Theorems.hex_26.hex_3c.Thm_SoberonConvexBody_SphereGeometry_coordinateReflection_apply
import Theorems.hex_b6.hex_be.Thm_SoberonConvexBody_SphereGeometry_signChange_apply
import Theorems.hex_87.hex_93.Thm_SoberonConvexBody_SphereGeometry_sphere_coordinateReflection_apply
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
import Theorems.hex_56.hex_fa.Thm_SoberonConvexBody_Tensors_IsONFrame_toONBasis_apply
import Theorems.hex_a2.hex_ca.Thm_SoberonConvexBody_Tensors_coordinateVector_apply
import Theorems.hex_77.hex_cb.Thm_SoberonConvexBody_Tensors_inner_coordinateVector_left
import Theorems.hex_65.hex_26.Thm_SoberonConvexBody_Tensors_inner_coordinateVector_right
import Theorems.hex_0d.hex_51.Thm_SoberonConvexBody_Tensors_norm_coordinateVector
import Theorems.hex_b0.hex_e1.Thm_SoberonConvexBody_Walsh4_abs_char
import Theorems.hex_4d.hex_75.Thm_SoberonConvexBody_Walsh4_charZ_empty
import Theorems.hex_2a.hex_38.Thm_SoberonConvexBody_Walsh4_char_empty
import Theorems.hex_bd.hex_12.Thm_SoberonConvexBody_Walsh4_transform_empty
import Theorems.hex_78.hex_0c.Thm_SoberonConvexBody_radialMeasure_zero
import Theorems.hex_e0.hex_df.Thm_SoberonConvexBody_volumeIoiPow_three_radialSlice
attribute [local simp] SoberonConvexBody.SphereGeometry.coordinateReflection_apply
attribute [local simp] SoberonConvexBody.SphereGeometry.signChange_apply
attribute [local simp] SoberonConvexBody.SphereGeometry.sphere_coordinateReflection_apply
attribute [local simp] SoberonConvexBody.Tensors.A_zero
attribute [local simp] SoberonConvexBody.Tensors.IsONFrame.toONBasis_apply
attribute [local simp] SoberonConvexBody.Tensors.coordinateVector_apply
attribute [local simp] SoberonConvexBody.Tensors.inner_coordinateVector_left
attribute [local simp] SoberonConvexBody.Tensors.inner_coordinateVector_right
attribute [local simp] SoberonConvexBody.Tensors.norm_coordinateVector
attribute [local simp] SoberonConvexBody.Walsh4.abs_char
attribute [local simp] SoberonConvexBody.Walsh4.charZ_empty
attribute [local simp] SoberonConvexBody.Walsh4.char_empty
attribute [local simp] SoberonConvexBody.Walsh4.transform_empty
attribute [local simp] SoberonConvexBody.radialMeasure_zero



set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators
open SoberonConvexBody.ShellBounds
open SphereGeometry
namespace SoberonConvexBody.ShellBounds
theorem _root_.solution (a b : Real) (ha : 0 ≤ a) (hab : a ≤ b) :
    Measure.volumeIoiPow 3 (radialBand a b) = ENNReal.ofReal ((b-a)/4) := by
  let A : Set Radius := {r | (r : Real)^4 ≤ a}
  let B : Set Radius := {r | (r : Real)^4 ≤ b}
  have hpow : Measurable fun r : Radius => (r : Real) ^ 4 := (continuous_subtype_val.pow 4).measurable
  have hA : MeasurableSet A := measurableSet_le hpow measurable_const
  have hsub : A ⊆ B := by
    intro r hr
    exact hr.trans hab
  have he : radialBand a b = B \ A := by
    ext r
    simp [radialBand, A, B, not_le, and_comm]
  have hAf : Measure.volumeIoiPow 3 A ≠ ⊤ := by
    rw [volumeIoiPow_three_radialSlice a ha]
    exact ENNReal.ofReal_ne_top
  rw [he, measure_sdiff hsub hA.nullMeasurableSet hAf,
    volumeIoiPow_three_radialSlice b (ha.trans hab),
    volumeIoiPow_three_radialSlice a ha,
    ← ENNReal.ofReal_sub (b / 4) (by positivity : 0 ≤ a / 4)]
  congr 1
  ring
end SoberonConvexBody.ShellBounds
