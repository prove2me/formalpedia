-- Prove2me | solution 1 for SoberonConvexBody.shrunken_linear_fourth_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:13:26.088319+00:00
-- url     : https://prove2.me/submissions/dee4e5f9-f99f-490d-8d35-47fff102d4c8

import Mathlib
import Definitions.hex_5b.hex_e6.Def_SoberonConvexBody_WulffVolume
import Definitions.hex_9c.hex_68.Def_SoberonConvexBody_RadialComparison
import Theorems.hex_86.hex_7f.Thm_SoberonConvexBody_linear_fourth_gap
import Theorems.hex_7b.hex_e7.Thm_SoberonConvexBody_BallCompactness_cfg_param
import Theorems.hex_7e.hex_19.Thm_SoberonConvexBody_BallReflection_reflection_apply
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
import Theorems.hex_f8.hex_34.Thm_SoberonConvexBody_angularPerturbation_zero
import Theorems.hex_a9.hex_65.Thm_SoberonConvexBody_direction_zero
import Theorems.hex_78.hex_0c.Thm_SoberonConvexBody_radialMeasure_zero
attribute [local simp] SoberonConvexBody.BallCompactness.cfg_param
attribute [local simp] SoberonConvexBody.BallReflection.reflection_apply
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
attribute [local simp] SoberonConvexBody.angularPerturbation_zero
attribute [local simp] SoberonConvexBody.direction_zero
attribute [local simp] SoberonConvexBody.radialMeasure_zero



set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
namespace SoberonConvexBody
theorem _root_.solution
    {a d : ℝ} (ha : |a| ≤ 1) (hd0 : 0 ≤ d)
    (ha2d : a^2 ≤ d) (hdsmall : d ≤ 1 / 4) :
    (1 + a / 4 - d)^4 ≤ 1 + a := by
  let R : ℝ := 1 + a / 4
  let s : ℝ := R - d
  have halow : -1 ≤ a := neg_le_of_abs_le ha
  have hR34 : (3 / 4 : ℝ) ≤ R := by
    dsimp [R]
    linarith
  have hRhalf : (1 / 2 : ℝ) ≤ R := by linarith
  have hshalf : (1 / 2 : ℝ) ≤ s := by
    dsimp [s]
    linarith
  have hR2 : (1 / 4 : ℝ) ≤ R^2 := by
    nlinarith
  have hs2 : (1 / 4 : ℝ) ≤ s^2 := by
    nlinarith
  have hsum : (1 : ℝ) ≤ R + s := by linarith
  have hsqsum : (1 / 2 : ℝ) ≤ R^2 + s^2 := by linarith
  have hsum0 : 0 ≤ R + s := le_trans (by norm_num) hsum
  have hdsum0 : 0 ≤ d * (R + s) := mul_nonneg hd0 hsum0
  have hfirst : d / 2 ≤ d * (R + s) / 2 := by
    have h := mul_le_mul_of_nonneg_left hsum hd0
    nlinarith
  have hsecond : d * (R + s) / 2 ≤ d * (R + s) * (R^2 + s^2) := by
    have h := mul_le_mul_of_nonneg_left hsqsum hdsum0
    nlinarith
  have hfactor :
      R^4 - s^4 = d * (R + s) * (R^2 + s^2) := by
    dsimp [s]
    ring
  have hloss : d / 2 ≤ R^4 - s^4 := by
    rw [hfactor]
    exact hfirst.trans hsecond
  have hgap := (linear_fourth_gap ha).2
  have hgapd : R^4 - (1 + a) ≤ d / 2 := by
    dsimp [R]
    linarith
  have hs : s^4 ≤ 1 + a := by
    linarith
  simpa [s, R] using hs
end SoberonConvexBody
