-- Prove2me | solution 1 for SoberonConvexBody.highWalsh_support_quadratic_expansion
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:23:57.980718+00:00
-- url     : https://prove2.me/submissions/73e29a65-1161-40bc-b299-1d18c534f4f2

import Mathlib
import Definitions.hex_9c.hex_68.Def_SoberonConvexBody_RadialComparison
import Definitions.hex_5d.hex_21.Def_SoberonConvexBody_SupportExpansion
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
import Theorems.hex_6b.hex_35.Thm_SoberonConvexBody_highWalsh_quadratic_expansion_robust
import Theorems.hex_18.hex_cc.Thm_SoberonConvexBody_highWalsh_supportBody_radialSet_quadratic
import Theorems.hex_78.hex_0c.Thm_SoberonConvexBody_radialMeasure_zero
import Theorems.hex_bb.hex_07.Thm_SoberonConvexBody_supportBody_radialSet_walsh_quadratic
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
theorem _root_.solution (tau : ℝ) :
    ∃ eps0 C : ℝ, 0 < eps0 ∧ 0 < C ∧
      ∀ eps c,
        |eps| < eps0 → UnitCfg c →
        (∀ I : Walsh4.Index, I.Nonempty → I.card ≤ 2 →
          walsh (supportMeasure tau eps) c I = 0) →
        ∃ q : Fin 4 → E4,
          Tensors.IsONFrame q ∧
          ‖highWalsh (supportMeasure tau eps) c -
            eps • scaledObstruction tau q‖ ≤ C * eps^2 := by
  rcases supportBody_radialSet_walsh_quadratic tau with
    ⟨epsT, CT, hepsT, hCT, htransferLow⟩
  rcases highWalsh_supportBody_radialSet_quadratic tau with
    ⟨epsV, CV, hepsV, hCV, htransferHigh⟩
  rcases highWalsh_quadratic_expansion_robust tau CT (le_of_lt hCT) with
    ⟨epsR, CR, hepsR, hCR, hradial⟩
  let eps0 : ℝ := min epsT (min epsV epsR)
  let C : ℝ := CV + CR
  have heps0 : 0 < eps0 := by
    dsimp [eps0]
    exact lt_min hepsT (lt_min hepsV hepsR)
  have hC : 0 < C := by
    dsimp [C]
    positivity
  refine ⟨eps0, C, heps0, hC, ?_⟩
  intro eps c heps hunit hlowSupport
  have hepsT' : |eps| < epsT :=
    lt_of_lt_of_le heps (by dsimp [eps0]; exact min_le_left _ _)
  have hepsV' : |eps| < epsV :=
    lt_of_lt_of_le heps (by
      dsimp [eps0]
      exact (min_le_right _ _).trans (min_le_left _ _))
  have hepsR' : |eps| < epsR :=
    lt_of_lt_of_le heps (by
      dsimp [eps0]
      exact (min_le_right _ _).trans (min_le_right _ _))
  have hlowRadial : ∀ I : Walsh4.Index, I.Nonempty → I.card ≤ 2 →
      |walsh (radialMeasure tau eps) c I| ≤ CT * eps^2 := by
    intro I hI hcard
    have hcomp := htransferLow eps hepsT' c I
    rw [hlowSupport I hI hcard, zero_sub, abs_neg] at hcomp
    exact hcomp
  rcases hradial eps c hepsR' hunit hlowRadial with ⟨q, hq, hrad⟩
  have htrans := htransferHigh eps hepsV' c
  refine ⟨q, hq, ?_⟩
  have hdecomp :
      highWalsh (supportMeasure tau eps) c - eps • scaledObstruction tau q =
        (highWalsh (supportMeasure tau eps) c -
          highWalsh (radialMeasure tau eps) c) +
        (highWalsh (radialMeasure tau eps) c -
          eps • scaledObstruction tau q) := by
    module
  rw [hdecomp]
  calc
    ‖(highWalsh (supportMeasure tau eps) c -
          highWalsh (radialMeasure tau eps) c) +
        (highWalsh (radialMeasure tau eps) c -
          eps • scaledObstruction tau q)‖
        ≤ ‖highWalsh (supportMeasure tau eps) c -
              highWalsh (radialMeasure tau eps) c‖ +
            ‖highWalsh (radialMeasure tau eps) c -
              eps • scaledObstruction tau q‖ := norm_add_le _ _
    _ ≤ CV * eps^2 + CR * eps^2 := add_le_add htrans hrad
    _ = C * eps^2 := by
      dsimp [C]
      ring
end SoberonConvexBody
