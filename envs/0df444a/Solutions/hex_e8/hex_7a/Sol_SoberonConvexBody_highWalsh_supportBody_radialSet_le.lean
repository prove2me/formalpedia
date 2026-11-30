-- Prove2me | solution 1 for SoberonConvexBody.highWalsh_supportBody_radialSet_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:21:01.934145+00:00
-- url     : https://prove2.me/submissions/6bd3f504-1a51-4504-a657-3ef203b5dba6

import Mathlib
import Definitions.hex_5b.hex_e6.Def_SoberonConvexBody_WulffVolume
import Definitions.hex_9c.hex_68.Def_SoberonConvexBody_RadialComparison
import Theorems.hex_52.hex_55.Thm_SoberonConvexBody_E5_norm_le_five_mul_of_coord_abs_le
import Theorems.hex_66.hex_66.Thm_SoberonConvexBody_supportBody_walsh_radialSet_le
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
    {tau eps L M D : ℝ}
    (hL : 0 ≤ L) (hM : 0 ≤ M) (hD0 : 0 ≤ D)
    (hDL : L^2 / 8 ≤ D) (hDM : M^2 ≤ D)
    (hlip : ∀ u v : E4, ‖u‖ = 1 → ‖v‖ = 1 →
      |angularPerturbation tau v - angularPerturbation tau u| ≤ L * ‖v - u‖)
    (hbound : ∀ u : E4, ‖u‖ = 1 → |angularPerturbation tau u| ≤ M)
    (heM : |eps| * M ≤ 1)
    (heL : |eps| * L ≤ 1 / 8)
    (hsmallD : D * eps^2 ≤ 1 / 4)
    (hdelta : 2 * D * eps^2 < 1)
    (c : HyperplaneCfg) :
    ‖highWalsh (supportMeasure tau eps) c -
      highWalsh (radialMeasure tau eps) c‖ ≤
      1280 * D * volume.real (Metric.closedBall (0 : E4) (3 / 2)) * eps^2 := by
  let a : ℝ :=
    256 * D * volume.real (Metric.closedBall (0 : E4) (3 / 2)) * eps^2
  have ha : 0 ≤ a := by
    dsimp [a]
    positivity
  have hcoords : ∀ i : Fin 5,
      |(highWalsh (supportMeasure tau eps) c -
        highWalsh (radialMeasure tau eps) c) i| ≤ a := by
    intro i
    have hcoord := supportBody_walsh_radialSet_le
      hL hM hD0 hDL hDM hlip hbound heM heL hsmallD hdelta c
    fin_cases i
    · simpa [highWalsh, a] using
        (hcoord ({1,2,3} : Walsh4.Index) :
          |walsh (supportMeasure tau eps) c {1,2,3} -
            walsh (radialMeasure tau eps) c {1,2,3}| ≤ a)
    · simpa [highWalsh, a] using
        (hcoord ({0,2,3} : Walsh4.Index) :
          |walsh (supportMeasure tau eps) c {0,2,3} -
            walsh (radialMeasure tau eps) c {0,2,3}| ≤ a)
    · simpa [highWalsh, a] using
        (hcoord ({0,1,3} : Walsh4.Index) :
          |walsh (supportMeasure tau eps) c {0,1,3} -
            walsh (radialMeasure tau eps) c {0,1,3}| ≤ a)
    · simpa [highWalsh, a] using
        (hcoord ({0,1,2} : Walsh4.Index) :
          |walsh (supportMeasure tau eps) c {0,1,2} -
            walsh (radialMeasure tau eps) c {0,1,2}| ≤ a)
    · simpa [highWalsh, a] using
        (hcoord ({0,1,2,3} : Walsh4.Index) :
          |walsh (supportMeasure tau eps) c {0,1,2,3} -
            walsh (radialMeasure tau eps) c {0,1,2,3}| ≤ a)
  calc
    ‖highWalsh (supportMeasure tau eps) c -
      highWalsh (radialMeasure tau eps) c‖
        ≤ 5 * a := E5_norm_le_five_mul_of_coord_abs_le ha hcoords
    _ = 1280 * D * volume.real (Metric.closedBall (0 : E4) (3 / 2)) * eps^2 := by
      dsimp [a]
      ring
end SoberonConvexBody
