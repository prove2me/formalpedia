-- Prove2me | solution 1 for SoberonConvexBody.BallLocal.coefficient_estimates
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:05:50.560597+00:00
-- url     : https://prove2.me/submissions/826ad14d-03e2-4afa-b627-4ae5b42d4d91

import Definitions.hex_1a.hex_0e.Def_SoberonConvexBody_AffineBall
import Definitions.hex_23.hex_48.Def_SoberonConvexBody_ShellStability
import Definitions.hex_65.hex_d2.Def_SoberonConvexBody_BallLocal
import Theorems.hex_3c.hex_ff.Thm_SoberonConvexBody_BallLocal_coordinateMoment_le_total
import Theorems.hex_f0.hex_8a.Thm_SoberonConvexBody_BallLocal_pair_gram_error
import Theorems.hex_fd.hex_e9.Thm_SoberonConvexBody_Ellipsoid_ambientCharacter_sphere
import Theorems.hex_02.hex_6a.Thm_SoberonConvexBody_Ellipsoid_integral_radius_remainder
import Theorems.hex_ac.hex_32.Thm_SoberonConvexBody_Ellipsoid_walsh_ball_eq_sphere
import Theorems.hex_fd.hex_3e.Thm_SoberonConvexBody_NearIdentity_equivalence_apply
import Theorems.hex_b7.hex_97.Thm_SoberonConvexBody_NearIdentity_exists_jacobian_neighborhood
import Theorems.hex_93.hex_92.Thm_SoberonConvexBody_NearIdentity_inverse_norm_le
import Theorems.hex_1f.hex_3b.Thm_SoberonConvexBody_NearIdentity_jacobian_pos
import Theorems.hex_8f.hex_27.Thm_SoberonConvexBody_NearIdentity_norm_four_le
import Theorems.hex_20.hex_39.Thm_SoberonConvexBody_NearIdentity_normalMap_error
import Theorems.hex_cf.hex_18.Thm_SoberonConvexBody_NearIdentity_opNorm_error
import Theorems.hex_7e.hex_55.Thm_SoberonConvexBody_SphereGeometry_coordinateMoment_pos
import Theorems.hex_26.hex_3c.Thm_SoberonConvexBody_SphereGeometry_coordinateReflection_apply
import Theorems.hex_af.hex_16.Thm_SoberonConvexBody_SphereGeometry_integral_character_quadraticSphere_high
import Theorems.hex_32.hex_2b.Thm_SoberonConvexBody_SphereGeometry_integral_character_quadraticSphere_pair
import Theorems.hex_bd.hex_4c.Thm_SoberonConvexBody_SphereGeometry_integral_character_quadraticSphere_singleton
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
theorem _root_.solution :
    ∃ delta : Real, 0 < delta ∧
      forall d c q, 0 ≤ d -> d < delta -> IsONFrame q ->
        (forall i, |c.offset i| ≤ d) -> (forall i, norm (c.normal i-q i) ≤ d) ->
        ∃ J : Real, 1/2 ≤ J ∧ J ≤ 2 ∧
          (forall i, |walsh ballMeasure c {i}+J*coordinateMoment {i}*c.offset i|
            ≤ remainderConstant*d^2) ∧
          (forall i j, i ≠ j ->
            |walsh ballMeasure c {i,j}-J*coordinateMoment {i,j}*
              inner Real (c.normal i) (c.normal j)| ≤ remainderConstant*d^2) ∧
          (forall I : Walsh4.Index, 3 ≤ I.card ->
            |walsh ballMeasure c I| ≤ remainderConstant*d^2) := by
  obtain ⟨eta,heta,hjac⟩ := exists_jacobian_neighborhood
  let delta : Real := min (eta/8) (1/10000)
  have hdelta : 0 < delta := by dsimp [delta]; positivity
  refine ⟨delta,hdelta,?_⟩
  intro d c q hd hsmall hq hoff hnormal
  have hdnum : d < 1/10000 := lt_of_lt_of_le hsmall (min_le_right _ _)
  have hdeta : 4*d < eta := by
    have h : d < eta/8 := lt_of_lt_of_le hsmall (min_le_left _ _)
    linarith
  let A : E4 →ₗ[Real] E4 := normalMap hq c.normal
  have hA : forall x, norm (A x-x) ≤ (4*d)*norm x := by
    intro x
    exact normalMap_error hq c.normal d hd hnormal x
  have hk : 4*d < 1 := by linarith
  let e := equivalence A (4*d) hk hA
  have he : forall x, e x = normalMap hq c.normal x := by intro x; rfl
  have he' : forall x, norm (e x-x) ≤ (4*d)*norm x := hA
  have hj : 1/2 ≤ jacobian e ∧ jacobian e ≤ 2 :=
    hjac e ((opNorm_error e (4*d) (by positivity) he').trans_lt hdeta)
  let t : E4 := WithLp.toLp 2 c.offset
  have ht : forall i, t i = c.offset i := by intro i; rfl
  have htn : norm t ≤ 4*d := norm_four_le t d hd hoff
  have hbeta : 4*d ≤ 1/800 := by linarith
  have hc : coeffC e t < 1 := by
    have hbt := inverse_norm_le e (4*d) (by linarith) he' t
    have hbt' : norm (e.symm t) ≤ 8*d := by linarith
    unfold coeffC
    nlinarith [norm_nonneg (e.symm t)]
  let J := jacobian e
  have hJ0 : 0 ≤ J := (jacobian_pos e).le
  have htotal : 0 ≤ sphereVolume.real Set.univ := ENNReal.toReal_nonneg
  have hmain (I : Walsh4.Index) :
      |walsh ballMeasure c I-(J/4)*
        (∫ u : UnitSphere, coordinateCharacter I u * firstPolynomial e t u ∂sphereVolume)|
        ≤ 104000*sphereVolume.real Set.univ*d^2 := by
    rw [show walsh ballMeasure c I = (J/4)*
        (∫ u : UnitSphere, coordinateCharacter I u * radius e t u ^ 4 ∂sphereVolume) from
      walsh_ball_eq_sphere c q hq e he t ht hc I]
    rw [← mul_sub,abs_mul,abs_of_nonneg (div_nonneg hJ0 (by norm_num))]
    have h := integral_radius_remainder e t (4*d) (by positivity) hbeta he' htn I
    have hm := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ J/4)
    have hjbound : J/4 ≤ 1/2 := by dsimp [J]; linarith [hj.2]
    have hm2 := mul_le_mul_of_nonneg_right hjbound
      (by positivity : 0 ≤ sphereVolume.real Set.univ * (13000*(4*d)^2))
    nlinarith
  refine ⟨J,hj.1,hj.2,?_,?_,?_⟩
  · intro i
    have hi := hmain {i}
    rw [firstPolynomial,integral_character_quadraticSphere_singleton] at hi
    have hid : walsh ballMeasure c {i}-(J/4)*((-4*t i)*coordinateMoment {i}) =
        walsh ballMeasure c {i}+J*coordinateMoment {i}*c.offset i := by rw [ht]; ring
    rw [hid] at hi
    have hcst : 104000*sphereVolume.real Set.univ*d^2 ≤ remainderConstant*d^2 := by
      unfold remainderConstant
      nlinarith [sq_nonneg d, mul_nonneg htotal (sq_nonneg d)]
    exact hi.trans hcst
  · intro i j hij
    have hi := hmain {i,j}
    rw [firstPolynomial,integral_character_quadraticSphere_pair i j hij] at hi
    have hgram := pair_gram_error c q hq e he d hd hnormal i j hij
    have hM := coordinateMoment_le_total ({i,j} : Walsh4.Index)
    have hM0 : 0 ≤ coordinateMoment ({i,j} : Walsh4.Index) := (coordinateMoment_pos _).le
    have hlinear : |J*coordinateMoment {i,j}*
        ((errorMatrix e i j+errorMatrix e j i)-inner Real (c.normal i) (c.normal j))|
        ≤ 2*sphereVolume.real Set.univ*d^2 := by
      rw [abs_mul,abs_mul,abs_of_nonneg hJ0,abs_of_nonneg hM0,abs_sub_comm]
      have hm1 := mul_le_mul hj.2 hM hM0 (by norm_num : (0 : Real) ≤ 2)
      have hm2 := mul_le_mul hm1 hgram (abs_nonneg _) (by positivity : 0 ≤ 2*sphereVolume.real Set.univ)
      nlinarith
    have hid : walsh ballMeasure c {i,j}-J*coordinateMoment {i,j}*
        inner Real (c.normal i) (c.normal j) =
        (walsh ballMeasure c {i,j}-(J/4)*
          ((4*errorMatrix e i j+4*errorMatrix e j i)*coordinateMoment {i,j}))+
        J*coordinateMoment {i,j}*
          ((errorMatrix e i j+errorMatrix e j i)-inner Real (c.normal i) (c.normal j)) := by ring
    rw [hid]
    apply (abs_add_le _ _).trans
    unfold remainderConstant
    nlinarith [sq_nonneg d, mul_nonneg htotal (sq_nonneg d)]
  · intro I hI
    have hi := hmain I
    rw [firstPolynomial,integral_character_quadraticSphere_high I hI,mul_zero,sub_zero] at hi
    apply hi.trans
    unfold remainderConstant
    nlinarith [sq_nonneg d, mul_nonneg htotal (sq_nonneg d)]
end SoberonConvexBody.BallLocal
