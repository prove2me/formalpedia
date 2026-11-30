-- Prove2me | solution 1 for SoberonConvexBody.smul_linearRadialSet_subset_shrunken
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:14:36.269896+00:00
-- url     : https://prove2.me/submissions/db83317e-1909-4567-a685-4128174209a1

import Mathlib
import Definitions.hex_4b.hex_eb.Def_SoberonConvexBody_WulffComparison
import Definitions.hex_f2.hex_a7.Def_SoberonConvexBody_Stability
import Definitions.hex_5b.hex_e6.Def_SoberonConvexBody_WulffVolume
import Theorems.hex_a9.hex_65.Thm_SoberonConvexBody_direction_zero
import Theorems.hex_f8.hex_34.Thm_SoberonConvexBody_angularPerturbation_zero
import Theorems.hex_a6.hex_a5.Thm_SoberonConvexBody_direction_pos_smul
import Theorems.hex_82.hex_a2.Thm_SoberonConvexBody_linearRadius_ge_half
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
attribute [local simp] SoberonConvexBody.radialMeasure_zero


attribute [local simp] SoberonConvexBody.direction_zero
attribute [local simp] SoberonConvexBody.angularPerturbation_zero

set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped Pointwise
namespace SoberonConvexBody
theorem _root_.solution
    {tau eps M D : ℝ} (_hM : 0 ≤ M) (hD : 0 ≤ D)
    (hbound : ∀ u : E4, ‖u‖ = 1 → |angularPerturbation tau u| ≤ M)
    (heM : |eps| * M ≤ 2)
    (hdelta : 2 * D * eps^2 < 1) :
    (1 - 2 * D * eps^2) • linearRadialSet tau eps ⊆
      shrunkenLinearRadialSet tau eps D := by
  let r : ℝ := 1 - 2 * D * eps^2
  have hr : 0 < r := by
    dsimp [r]
    linarith
  have hr1 : r ≤ 1 := by
    dsimp [r]
    nlinarith [sq_nonneg eps]
  intro y hy
  rcases (Set.mem_smul_set).mp hy with ⟨x, hx, rfl⟩
  by_cases hx0 : x = 0
  · subst x
    simp [shrunkenLinearRadialSet, direction_zero, angularPerturbation_zero]
    nlinarith [sq_nonneg eps]
  · have hdir : direction (r • x) = direction x := direction_pos_smul hr hx0
    have hscale : ‖r • x‖ ≤ r * (1 + (eps / 4) * angularPerturbation tau (direction x)) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      exact mul_le_mul_of_nonneg_left hx (le_of_lt hr)
    have hRhalf := linearRadius_ge_half (M := M) (by positivity) hbound heM x
    have hdrop :
        r * (1 + (eps / 4) * angularPerturbation tau (direction x)) ≤
          1 + (eps / 4) * angularPerturbation tau (direction x) - D * eps^2 := by
      dsimp [r]
      have :
          (1 - 2 * D * eps^2) * (1 + (eps / 4) * angularPerturbation tau (direction x)) =
            (1 + (eps / 4) * angularPerturbation tau (direction x)) -
              2 * D * eps^2 * (1 + (eps / 4) * angularPerturbation tau (direction x)) := by ring
      rw [this]
      have : D * eps^2 ≤ 2 * D * eps^2 * (1 + (eps / 4) * angularPerturbation tau (direction x)) := by
        calc
          D * eps^2 = 2 * D * eps^2 * (1 / 2) := by ring
          _ ≤ 2 * D * eps^2 * (1 + (eps / 4) * angularPerturbation tau (direction x)) := by
            have hcoeff : 0 ≤ 2 * D * eps^2 := by positivity
            exact mul_le_mul_of_nonneg_left hRhalf hcoeff
      linarith
    show ‖r • x‖ ≤
      1 + (eps / 4) * angularPerturbation tau (direction (r • x)) - D * eps^2
    rw [hdir]
    exact hscale.trans hdrop
end SoberonConvexBody
