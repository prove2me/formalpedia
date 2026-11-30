-- Prove2me | solution 1 for SoberonConvexBody.SphereGeometry.integral_character_framePolynomial_high012
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:13:31.312868+00:00
-- url     : https://prove2.me/submissions/f7a9e4bf-9ee9-45a8-a5ac-e4747b5c5a78

import Definitions.hex_b5.hex_72.Def_SoberonConvexBody_SphereMeasure
import Definitions.hex_1a.hex_ee.Def_SoberonConvexBody_TensorParity
import Definitions.hex_e6.hex_51.Def_SoberonConvexBody_Walsh4
import Definitions.hex_35.hex_7d.Def_SoberonConvexBody_SphereParity
import Theorems.hex_b6.hex_be.Thm_SoberonConvexBody_SphereGeometry_signChange_apply
import Theorems.hex_19.hex_81.Thm_SoberonConvexBody_SphereGeometry_integral_cubeAverage
import Theorems.hex_8e.hex_62.Thm_SoberonConvexBody_SphereGeometry_character_mul_coordinates
import Theorems.hex_7d.hex_16.Thm_SoberonConvexBody_SphereGeometry_cube_average_to_signAverage4
import Theorems.hex_4e.hex_92.Thm_SoberonConvexBody_SphereGeometry_integrable_character_framePolynomial
import Theorems.hex_34.hex_5a.Thm_SoberonConvexBody_SphereGeometry_cubeAverage_character_framePolynomial
import Theorems.hex_31.hex_1e.Thm_SoberonConvexBody_SphereGeometry_ae_all_coordinates_ne_zero
import Theorems.hex_26.hex_3c.Thm_SoberonConvexBody_SphereGeometry_coordinateReflection_apply
import Theorems.hex_87.hex_93.Thm_SoberonConvexBody_SphereGeometry_sphere_coordinateReflection_apply
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
import Theorems.hex_c4.hex_95.Thm_SoberonConvexBody_Tensors_signAverage4_high012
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
private theorem cube_average_framePolynomial_high012
    (tau : Real) (q : Fin 4 -> V) (u : UnitSphere) :
    (1 / 16 : Real) * (∑ s : SignQuad, cubeCharacter {0,1,2} s *
      framePolynomial tau q (sphereMap (signChange s) u)) =
      6 * (((u : V) 0) * ((u : V) 1) * ((u : V) 2)) * Tensors.A tau (q 0) (q 1) (q 2) := by
  have h := Tensors.signAverage4_high012 tau q
    ((u : V) 0) ((u : V) 1) ((u : V) 2) ((u : V) 3)
  rw [← cube_average_to_signAverage4] at h
  simpa [cubeCharacter, framePolynomial, sphereMap_coe, signChange_apply,
    quadPattern, mul_assoc] using h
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
    (tau : Real) (q : Fin 4 -> V) :
    (∫ u, coordinateCharacter {0,1,2} u * framePolynomial tau q u
      ∂ sphereVolume) =
      6 * coordinateMoment {0,1,2} * Tensors.A tau (q 0) (q 1) (q 2) := by
  have havg : cubeAverage
      (fun u => coordinateCharacter {0,1,2} u * framePolynomial tau q u)
      =ᵐ[sphereVolume] (fun u => 6 * absCoordinateProduct {0,1,2} u * Tensors.A tau (q 0) (q 1) (q 2)) := by
    filter_upwards [ae_all_coordinates_ne_zero] with u hu
    rw [cubeAverage_character_framePolynomial tau q {0,1,2} u hu,
      cube_average_framePolynomial_high012]
    have hp : coordinateCharacter {0,1,2} u * (((u : V) 0) * ((u : V) 1) * ((u : V) 2)) =
        absCoordinateProduct {0,1,2} u := by
      simpa [mul_assoc] using character_mul_coordinates {0,1,2} u
    calc
      coordinateCharacter {0,1,2} u * (6 * (((u : V) 0) * ((u : V) 1) * ((u : V) 2)) * Tensors.A tau (q 0) (q 1) (q 2)) =
          6 * (coordinateCharacter {0,1,2} u * (((u : V) 0) * ((u : V) 1) * ((u : V) 2))) * Tensors.A tau (q 0) (q 1) (q 2) := by ring
      _ = 6 * absCoordinateProduct {0,1,2} u * Tensors.A tau (q 0) (q 1) (q 2) := by rw [hp]
  calc
    (∫ u, coordinateCharacter {0,1,2} u * framePolynomial tau q u
        ∂ sphereVolume) =
        ∫ u, cubeAverage
          (fun v => coordinateCharacter {0,1,2} v * framePolynomial tau q v) u
          ∂ sphereVolume :=
      (integral_cubeAverage _ (integrable_character_framePolynomial tau q {0,1,2})).symm
    _ = ∫ u, 6 * absCoordinateProduct {0,1,2} u * Tensors.A tau (q 0) (q 1) (q 2)
          ∂ sphereVolume := integral_congr_ae havg
    _ = 6 * coordinateMoment {0,1,2} * Tensors.A tau (q 0) (q 1) (q 2) := by
      rw [integral_mul_const, integral_const_mul]
      rfl
end SoberonConvexBody.SphereGeometry
