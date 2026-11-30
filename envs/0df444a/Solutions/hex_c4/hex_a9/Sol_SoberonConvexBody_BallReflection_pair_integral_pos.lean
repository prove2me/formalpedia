-- Prove2me | solution 1 for SoberonConvexBody.BallReflection.pair_integral_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:02:58.025878+00:00
-- url     : https://prove2.me/submissions/c93b2e4f-b8bc-487a-aa9b-21fa7a943961

import Definitions.hex_65.hex_d2.Def_SoberonConvexBody_BallLocal
import Definitions.hex_1f.hex_12.Def_SoberonConvexBody_BallReflection
import Theorems.hex_1f.hex_d2.Thm_SoberonConvexBody_BallReflection_ae_inner_ne
import Theorems.hex_7e.hex_19.Thm_SoberonConvexBody_BallReflection_reflection_apply
import Theorems.hex_b9.hex_a2.Thm_SoberonConvexBody_BallReflection_integral_comp_ball_isometry
import Theorems.hex_06.hex_00.Thm_SoberonConvexBody_BallReflection_integrable_abs_bounded
import Theorems.hex_38.hex_0e.Thm_SoberonConvexBody_BallReflection_integral_pos_of_open
import Theorems.hex_7d.hex_08.Thm_SoberonConvexBody_BallReflection_integrable_pair
import Theorems.hex_92.hex_0a.Thm_SoberonConvexBody_BallReflection_reflection_sign_difference_nonneg
import Theorems.hex_fd.hex_e9.Thm_SoberonConvexBody_Ellipsoid_ambientCharacter_sphere
import Theorems.hex_fd.hex_3e.Thm_SoberonConvexBody_NearIdentity_equivalence_apply
import Theorems.hex_3f.hex_c5.Thm_SoberonConvexBody_SphereGeometry_closedSign_neg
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


attribute [local simp] SoberonConvexBody.BallReflection.reflection_apply

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.BallReflection
open Set MeasureTheory
open scoped BigOperators
open Tensors SphereGeometry BallLocal
namespace SoberonConvexBody.BallReflection
theorem _root_.solution (a b : E4) (ha : norm a=1)
    (halpha : 0 < inner Real a b) : 0 < ∫ x, pair a b x ∂ballMeasure := by
  let alpha := inner Real a b
  let g : E4 -> Real := fun x => closedSign (inner Real x a) *
    closedSign (inner Real x b-2*alpha*inner Real x a)
  have hgi : Integrable g ballMeasure := by
    have hca : Continuous (fun x : E4 => inner Real x a) := continuous_id.inner continuous_const
    have hcb : Continuous (fun x : E4 => inner Real x b - 2*alpha*inner Real x a) :=
      (continuous_id.inner continuous_const).sub (continuous_const.mul hca)
    have hma : Measurable (fun x => closedSign (inner Real x a)) := by
      dsimp [closedSign]
      exact Measurable.ite (measurableSet_le measurable_const hca.measurable) measurable_const measurable_const
    have hmb : Measurable (fun x => closedSign (inner Real x b - 2*alpha*inner Real x a)) := by
      dsimp [closedSign]
      exact Measurable.ite (measurableSet_le measurable_const hcb.measurable) measurable_const measurable_const
    apply integrable_abs_bounded _ (hma.mul hmb) 1
    intro x
    simp [g,abs_mul]
  have hne : a ≠ 0 := by intro hz; simp [hz] at ha
  have href (x : E4) : inner Real (reflection a ha x) b =
      inner Real x b-2*alpha*inner Real x a := by
    simp only [reflection_apply,reflectFun,inner_sub_left,real_inner_smul_left,alpha]
    ring
  have heq : (fun x => pair a b (reflection a ha x)) =ᵐ[ballMeasure] (fun x => -g x) := by
    filter_upwards [ae_inner_ne a hne 0] with x hx
    simp only [pair,single,sub_zero,reflection_apply,reflectFun_inner_self a x ha]
    rw [show inner Real (reflectFun a x) b = inner Real x b-2*alpha*inner Real x a from href x,
      closedSign_neg _ hx]
    dsimp [g]
    ring
  have hrot := integral_comp_ball_isometry (reflection a ha) (pair a b)
  rw [integral_congr_ae heq,integral_neg] at hrot
  let S : Set E4 := {x | norm x < 1 ∧ 0 < inner Real x a ∧ 0 < inner Real x b ∧
    inner Real x b-2*alpha*inner Real x a < 0}
  have hS : IsOpen S := by
    have h1 : Continuous (fun x : E4 => norm x) := continuous_norm
    have h2 : Continuous (fun x : E4 => inner Real x a) := continuous_id.inner continuous_const
    have h3 : Continuous (fun x : E4 => inner Real x b) := continuous_id.inner continuous_const
    have h4 : Continuous (fun x : E4 => inner Real x b - 2*alpha*inner Real x a) := h3.sub (continuous_const.mul h2)
    exact (isOpen_lt h1 continuous_const).inter
      ((isOpen_lt continuous_const h2).inter
        ((isOpen_lt continuous_const h3).inter
          (isOpen_lt h4 continuous_const)))
  have ha2 : inner Real a a=1 := by rw [real_inner_self_eq_norm_sq,ha]; norm_num
  have hSne : S.Nonempty := by
    refine ⟨(1/2 : Real) • a,?_⟩
    have hn : norm ((1/2 : Real) • a) < 1 := by
      norm_num [norm_smul,ha]
    have hpa : inner Real ((1/2 : Real) • a) a = 1/2 := by
      rw [real_inner_smul_left,ha2,mul_one]
    have hpb : inner Real ((1/2 : Real) • a) b = alpha/2 := by
      rw [real_inner_smul_left]
      dsimp [alpha]
      ring
    change norm ((1/2 : Real) • a) < 1 ∧
      0 < inner Real ((1/2 : Real) • a) a ∧
      0 < inner Real ((1/2 : Real) • a) b ∧
      inner Real ((1/2 : Real) • a) b-2*alpha*inner Real ((1/2 : Real) • a) a < 0
    rw [hpa,hpb]
    have hp : 0 < alpha := halpha
    exact ⟨hn,by norm_num,by linarith,by nlinarith⟩
  have hpos : 0 < ∫ x, (pair a b x-g x) ∂ballMeasure := by
    apply integral_pos_of_open (fun x => pair a b x - g x) ((integrable_pair a b).sub hgi)
      (fun x => by
        have h := reflection_sign_difference_nonneg (inner Real x a) (inner Real x b) alpha halpha.le
        dsimp [pair, single, g]
        ring_nf at h ⊢
        exact h)
      S hS hSne
    · intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hx.1.le
    · intro x hx
      have hpa : 0 ≤ inner Real x a := hx.2.1.le
      have hpb : 0 ≤ inner Real x b := hx.2.2.1.le
      have hn : ¬ 0 ≤ inner Real x b-2*alpha*inner Real x a :=
        not_le_of_gt hx.2.2.2
      have h1 : 0 ≤ inner Real x a - 0 := by linarith
      have h2 : 0 ≤ inner Real x b - 0 := by linarith
      have h3 : 0 ≤ inner Real x a := hpa
      have h4 : ¬ 0 ≤ inner Real x b - 2 * alpha * inner Real x a := hn
      dsimp [pair, single, g, closedSign]
      rw [if_pos h1, if_pos h2, if_pos h3, if_neg h4]
      norm_num
  rw [integral_sub (integrable_pair a b) hgi] at hpos
  linarith
end SoberonConvexBody.BallReflection
