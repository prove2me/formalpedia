-- Prove2me | solution 2 for SoberonConvexBody.SphereGeometry.integral_character_quadraticSphere
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:38:25.424331+00:00
-- url     : https://prove2.me/submissions/f4692476-6d18-4b0b-87e9-643ad3963ffe

import Definitions.hex_35.hex_7d.Def_SoberonConvexBody_SphereParity
import Definitions.hex_eb.hex_4b.Def_SoberonConvexBody_SphereQuadratic
import Theorems.hex_e8.hex_59.Thm_SoberonConvexBody_SphereGeometry_integral_character_coordinate
import Theorems.hex_3b.hex_00.Thm_SoberonConvexBody_SphereGeometry_integral_character_coordinate_mul
import Theorems.hex_9e.hex_0b.Thm_SoberonConvexBody_SphereGeometry_integral_character_sum
import Theorems.hex_26.hex_3c.Thm_SoberonConvexBody_SphereGeometry_coordinateReflection_apply
import Theorems.hex_a6.hex_ac.Thm_SoberonConvexBody_SphereGeometry_integrable_sign_mul_continuous
import Theorems.hex_4e.hex_47.Thm_SoberonConvexBody_SphereGeometry_integral_coordinateCharacter_eq_zero
import Theorems.hex_e9.hex_3d.Thm_SoberonConvexBody_SphereGeometry_measurable_coordinateCharacter
import Theorems.hex_b6.hex_be.Thm_SoberonConvexBody_SphereGeometry_signChange_apply
import Theorems.hex_87.hex_93.Thm_SoberonConvexBody_SphereGeometry_sphere_coordinateReflection_apply
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
import Theorems.hex_b0.hex_e1.Thm_SoberonConvexBody_Walsh4_abs_char
import Theorems.hex_4d.hex_75.Thm_SoberonConvexBody_Walsh4_charZ_empty
import Theorems.hex_2a.hex_38.Thm_SoberonConvexBody_Walsh4_char_empty
import Theorems.hex_bd.hex_12.Thm_SoberonConvexBody_Walsh4_transform_empty
attribute [local simp] SoberonConvexBody.SphereGeometry.coordinateReflection_apply
attribute [local simp] SoberonConvexBody.SphereGeometry.signChange_apply
attribute [local simp] SoberonConvexBody.SphereGeometry.sphere_coordinateReflection_apply
attribute [local simp] SoberonConvexBody.Tensors.A_zero
attribute [local simp] SoberonConvexBody.Walsh4.abs_char
attribute [local simp] SoberonConvexBody.Walsh4.charZ_empty
attribute [local simp] SoberonConvexBody.Walsh4.char_empty
attribute [local simp] SoberonConvexBody.Walsh4.transform_empty



set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.SphereGeometry
open Set MeasureTheory
open scoped BigOperators
set_option maxRecDepth 200000
set_option maxHeartbeats 0
namespace SoberonConvexBody.SphereGeometry
theorem _root_.solution (I : Finset (Fin 4)) (hI : I.Nonempty)
    (a : Real) (b : Fin 4 -> Real) (m : Fin 4 -> Fin 4 -> Real) :
    (∫ u : UnitSphere, coordinateCharacter I u * quadraticSphere a b m u
      ∂sphereVolume) =
    (∑ i : Fin 4, b i * (if I = {i} then coordinateMoment {i} else 0)) +
    (∑ i : Fin 4, ∑ j : Fin 4,
      m i j * (if i ≠ j ∧ I = {i,j} then coordinateMoment {i,j} else 0)) := by
  have hi := integrable_sign_mul_continuous (coordinateCharacter I)
    (fun u : UnitSphere => a + ∑ i : Fin 4, b i * (u : V) i)
    (measurable_coordinateCharacter I) (abs_coordinateCharacter I) (by fun_prop)
  have hj := integrable_sign_mul_continuous (coordinateCharacter I)
    (fun u : UnitSphere => ∑ i : Fin 4, ∑ j : Fin 4,
      m i j * ((u : V) i * (u : V) j))
    (measurable_coordinateCharacter I) (abs_coordinateCharacter I) (by fun_prop)
  have h0 := integrable_sign_mul_continuous (coordinateCharacter I)
    (fun _u : UnitSphere => a)
    (measurable_coordinateCharacter I) (abs_coordinateCharacter I) continuous_const
  have h1 := integrable_sign_mul_continuous (coordinateCharacter I)
    (fun u : UnitSphere => ∑ i : Fin 4, b i * (u : V) i)
    (measurable_coordinateCharacter I) (abs_coordinateCharacter I) (by fun_prop)
  have h_add : (fun u : UnitSphere => coordinateCharacter I u * quadraticSphere a b m u) =
      (fun u => (coordinateCharacter I u * (a + ∑ i : Fin 4, b i * (u : V) i)) +
        (coordinateCharacter I u * (∑ i : Fin 4, ∑ j : Fin 4, m i j * ((u : V) i * (u : V) j)))) := by
    ext u
    simp only [quadraticSphere]
    ring
  rw [h_add, integral_add hi hj]
  have h_add2 : (fun u : UnitSphere => coordinateCharacter I u * (a + ∑ i : Fin 4, b i * (u : V) i)) =
      (fun u => coordinateCharacter I u * a + coordinateCharacter I u * ∑ i : Fin 4, b i * (u : V) i) := by
    ext u
    ring
  rw [h_add2, integral_add h0 h1,
    integral_mul_const, integral_coordinateCharacter_eq_zero I hI, zero_mul, zero_add]
  rw [integral_character_sum Finset.univ I
    (fun i u => b i * (u : V) i) (by intro i _; fun_prop)]
  rw [integral_character_sum Finset.univ I
    (fun i u => ∑ j : Fin 4, m i j * ((u : V) i * (u : V) j))
    (by intro i _; fun_prop)]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    have he : (fun u : UnitSphere => coordinateCharacter I u * (b i * (u : V) i)) =
        (fun u => b i * (coordinateCharacter I u * (u : V) i)) := by
      funext u; ring
    rw [he, integral_const_mul, integral_character_coordinate]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_character_sum Finset.univ I
      (fun j u => m i j * ((u : V) i * (u : V) j)) (by intro j _; fun_prop)]
    apply Finset.sum_congr rfl
    intro j _
    have he : (fun u : UnitSphere =>
        coordinateCharacter I u * (m i j * ((u : V) i * (u : V) j))) =
        (fun u => m i j * (coordinateCharacter I u * ((u : V) i * (u : V) j))) := by
      funext u; ring
    rw [he, integral_const_mul, integral_character_coordinate_mul I hI]
end SoberonConvexBody.SphereGeometry
