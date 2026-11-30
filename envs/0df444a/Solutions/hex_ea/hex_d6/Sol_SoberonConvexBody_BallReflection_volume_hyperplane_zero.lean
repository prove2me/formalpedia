-- Prove2me | solution 1 for SoberonConvexBody.BallReflection.volume_hyperplane_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:57:42.577172+00:00
-- url     : https://prove2.me/submissions/c4253622-9c4b-4e6b-8c4e-81384cf075b0

import Definitions.hex_65.hex_d2.Def_SoberonConvexBody_BallLocal
import Definitions.hex_1f.hex_12.Def_SoberonConvexBody_BallReflection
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
open SoberonConvexBody SoberonConvexBody.BallReflection
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry BallLocal
namespace SoberonConvexBody.BallReflection
theorem _root_.solution (a : E4) (ha : a ≠ 0) (t : Real) :
    (volume : Measure E4) {x | inner Real x a=t} = 0 := by
  have ha2 : 0 < inner Real a a := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr ha)
  have hk : normalKernel a ≠ ⊤ := by
    intro he
    have hmem : a ∈ normalKernel a := by rw [he]; trivial
    change inner Real a a=0 at hmem
    linarith
  have hnull := volume.addHaar_submodule (normalKernel a) hk
  have hK : MeasurableSet (normalKernel a : Set E4) :=
    (isClosed_eq (by fun_prop) continuous_const).measurableSet
  let z : E4 := (t / inner Real a a) • a
  have hz : inner Real z a=t := by
    dsimp [z]
    rw [real_inner_smul_left]
    field_simp [ha2.ne']
  have hid : {x : E4 | inner Real x a=t} =
      (fun x : E4 => x-z) ⁻¹' (normalKernel a : Set E4) := by
    ext x
    change inner Real x a=t ↔ inner Real (x-z) a=0
    rw [inner_sub_left,hz,sub_eq_zero]
  rw [hid]
  calc
    volume ((fun x : E4 => x-z) ⁻¹' (normalKernel a : Set E4)) =
        Measure.map (fun x : E4 => x-z) volume (normalKernel a) := by
      rw [Measure.map_apply (by fun_prop) hK]
    _ = volume (normalKernel a) := by rw [map_sub_right_eq_self]
    _ = 0 := hnull
end SoberonConvexBody.BallReflection
