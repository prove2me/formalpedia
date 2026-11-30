-- Prove2me | solution 1 for SoberonConvexBody.SphereGeometry.coordinateCharacter_signChange
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:10:40.715974+00:00
-- url     : https://prove2.me/submissions/49a9c40e-f222-4d9e-9a9a-a14c76b97592

import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure
import Definitions.hex_1a.hex_ee.Def_SoberonConvexBody_TensorParity
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
import Definitions.hex_35.hex_7d.Def_SoberonConvexBody_SphereParity
import Theorems.hex_3f.hex_c5.Thm_SoberonConvexBody_SphereGeometry_closedSign_neg
import Theorems.hex_b6.hex_be.Thm_SoberonConvexBody_SphereGeometry_signChange_apply
import Theorems.hex_26.hex_3c.Thm_SoberonConvexBody_SphereGeometry_coordinateReflection_apply
import Theorems.hex_87.hex_93.Thm_SoberonConvexBody_SphereGeometry_sphere_coordinateReflection_apply
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
import Theorems.hex_b0.hex_e1.Thm_SoberonConvexBody_Walsh4_abs_char
import Theorems.hex_4d.hex_75.Thm_SoberonConvexBody_Walsh4_charZ_empty
import Theorems.hex_2a.hex_38.Thm_SoberonConvexBody_Walsh4_char_empty
import Theorems.hex_bd.hex_12.Thm_SoberonConvexBody_Walsh4_transform_empty
attribute [local simp] SoberonConvexBody.SphereGeometry.coordinateReflection_apply
attribute [local simp] SoberonConvexBody.SphereGeometry.sphere_coordinateReflection_apply
attribute [local simp] SoberonConvexBody.Tensors.A_zero
attribute [local simp] SoberonConvexBody.Walsh4.abs_char
attribute [local simp] SoberonConvexBody.Walsh4.charZ_empty
attribute [local simp] SoberonConvexBody.Walsh4.char_empty
attribute [local simp] SoberonConvexBody.Walsh4.transform_empty


attribute [local simp] SoberonConvexBody.SphereGeometry.signChange_apply
section
noncomputable section
namespace SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 0
private theorem closedSign_signFactor (b : Bool) (x : Real) (hx : x ≠ 0) :
    closedSign (signFactor b * x) = signFactor b * closedSign x := by
  cases b
  · simpa [signFactor] using closedSign_neg x hx
  · simp [signFactor]
end SoberonConvexBody.SphereGeometry
end
end

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped BigOperators
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace SoberonConvexBody.SphereGeometry
theorem _root_.solution
    (I : Finset (Fin 4)) (s : SignQuad) (u : UnitSphere)
    (hu : forall i : Fin 4, (u : V) i ≠ 0) :
    coordinateCharacter I (sphereMap (signChange s) u) =
      cubeCharacter I s * coordinateCharacter I u := by
  unfold coordinateCharacter cubeCharacter
  simp only [sphereMap_coe, signChange_apply]
  simp_rw [closedSign_signFactor _ _ (hu _)]
  rw [Finset.prod_mul_distrib]
end SoberonConvexBody.SphereGeometry
