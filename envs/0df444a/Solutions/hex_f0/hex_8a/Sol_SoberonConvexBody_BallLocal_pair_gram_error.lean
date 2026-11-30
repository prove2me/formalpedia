-- Prove2me | solution 1 for SoberonConvexBody.BallLocal.pair_gram_error
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:02:42.927383+00:00
-- url     : https://prove2.me/submissions/be1a1fe3-87bb-4b4e-b105-01d6c56cca87

import Definitions.hex_1a.hex_0e.Def_SoberonConvexBody_AffineBall
import Definitions.hex_23.hex_48.Def_SoberonConvexBody_ShellStability
import Definitions.hex_65.hex_d2.Def_SoberonConvexBody_BallLocal
import Theorems.hex_d0.hex_33.Thm_SoberonConvexBody_BallLocal_errorMatrix_normal
import Theorems.hex_fd.hex_e9.Thm_SoberonConvexBody_Ellipsoid_ambientCharacter_sphere
import Theorems.hex_fd.hex_3e.Thm_SoberonConvexBody_NearIdentity_equivalence_apply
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
attribute [local simp] SoberonConvexBody.Ellipsoid.ambientCharacter_sphere
attribute [local simp] SoberonConvexBody.NearIdentity.equivalence_apply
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
open SoberonConvexBody SoberonConvexBody.BallLocal
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry NearIdentity Ellipsoid
namespace SoberonConvexBody.BallLocal
theorem _root_.solution (c : HyperplaneCfg) (q : Fin 4 -> E4) (hq : IsONFrame q)
    (e : E4 ≃ₗ[Real] E4) (he : forall x, e x = normalMap hq c.normal x)
    (d : Real) (hd : 0 ≤ d) (hn : forall i, norm (c.normal i-q i) ≤ d)
    (i j : Fin 4) (hij : i ≠ j) :
    |inner Real (c.normal i) (c.normal j)-(errorMatrix e i j+errorMatrix e j i)| ≤ d^2 := by
  have hid : inner Real (c.normal i) (c.normal j)-(errorMatrix e i j+errorMatrix e j i) =
      inner Real (c.normal i-q i) (c.normal j-q j) := by
    rw [errorMatrix_normal c q hq e he, errorMatrix_normal c q hq e he]
    simp only [if_neg hij,if_neg (Ne.symm hij),sub_zero,inner_sub_left,inner_sub_right,
      hq i j,if_neg hij,real_inner_comm (q i) (c.normal j)]
    ring
  rw [hid]
  calc
    |inner Real (c.normal i-q i) (c.normal j-q j)| ≤
        norm (c.normal i-q i)*norm (c.normal j-q j) := abs_real_inner_le_norm _ _
    _ ≤ d*d := mul_le_mul (hn i) (hn j) (norm_nonneg _) hd
    _ = d^2 := by ring
end SoberonConvexBody.BallLocal
