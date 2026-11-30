-- Prove2me | solution 1 for smoothSupportCurve_not_mem_smoothSupportOpenEnvelope
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T14:29:56.940485+00:00
-- url     : https://prove2.me/submissions/bb036405-d879-4a09-ad9f-8374d44230c5

import Definitions.hex_ec.hex_3e.Def_Operator_Crouzeix_SmoothSupportCurve
import Definitions.hex_33.hex_0a.Def_Operator_Crouzeix_SmoothSupportEnvelopeApproximation
import Definitions.hex_97.hex_09.Def_Operator_Crouzeix_SmoothSupportCurveGlobal
import Theorems.hex_52.hex_a0.Thm_polytopeDirectionalValue_smoothSupportUnitNormal_self
import Theorems.hex_ec.hex_48.Thm_SmoothJordanDomain_canonicalOrientation_carrier
import Theorems.hex_28.hex_e5.Thm_SmoothJordanDomain_canonicalOrientation_hasMergelyanPolynomialApproximation_iff
import Theorems.hex_6a.hex_fe.Thm_SmoothJordanDomain_reverseOrientation_boundaryParam
import Theorems.hex_b6.hex_a9.Thm_SmoothJordanDomain_reverseOrientation_carrier
import Theorems.hex_20.hex_32.Thm_SmoothJordanDomain_reverseOrientation_hasMergelyanPolynomialApproximation_iff
import Theorems.hex_5c.hex_fe.Thm_StrictNestedSmoothJordanExhaustion_closedBall_domain_boundaryParam
import Theorems.hex_b9.hex_05.Thm_StrictNestedSmoothJordanExhaustion_closedBall_domain_boundaryParam_deriv
import Theorems.hex_6a.hex_7e.Thm_StrictNestedSmoothJordanExhaustion_closedBall_domain_boundaryParam_outwardNormal
import Theorems.hex_08.hex_23.Thm_StrictNestedSmoothJordanExhaustion_closedBall_domain_carrier
import Theorems.hex_8f.hex_f6.Thm_StrictNestedSmoothJordanExhaustion_closedBall_domain_closure_carrier
import Theorems.hex_d5.hex_b7.Thm_StrictNestedSmoothJordanExhaustion_closedBall_domain_frontier_carrier
import Theorems.hex_05.hex_d1.Thm_crouzeixPolynomialBoundaryPhaseTransform_zero
import Theorems.hex_24.hex_2e.Thm_crouzeixPolynomialScalarCompanionBoundaryValue_zero
import Theorems.hex_80.hex_1c.Thm_crouzeixPolynomialScalarCompanionDeriv_zero
import Theorems.hex_64.hex_91.Thm_crouzeixPolynomialScalarCompanionRegularized_zero
import Theorems.hex_ff.hex_60.Thm_crouzeixPolynomialScalarCompanion_zero
import Theorems.hex_54.hex_d0.Thm_isOpen_smoothSupportOpenEnvelope
import Theorems.hex_d4.hex_c5.Thm_mem_numericalRange
import Theorems.hex_bc.hex_33.Thm_polytopeDirectionalValue_smoothSupportCurve_self
import Theorems.hex_e2.hex_7a.Thm_smoothSupportDirectionalLinearMap_apply
attribute [local simp] SmoothJordanDomain.canonicalOrientation_carrier
attribute [local simp] SmoothJordanDomain.canonicalOrientation_hasMergelyanPolynomialApproximation_iff
attribute [local simp] SmoothJordanDomain.reverseOrientation_boundaryParam
attribute [local simp] SmoothJordanDomain.reverseOrientation_carrier
attribute [local simp] SmoothJordanDomain.reverseOrientation_hasMergelyanPolynomialApproximation_iff
attribute [local simp] StrictNestedSmoothJordanExhaustion.closedBall_domain_boundaryParam
attribute [local simp] StrictNestedSmoothJordanExhaustion.closedBall_domain_boundaryParam_deriv
attribute [local simp] StrictNestedSmoothJordanExhaustion.closedBall_domain_boundaryParam_outwardNormal
attribute [local simp] StrictNestedSmoothJordanExhaustion.closedBall_domain_carrier
attribute [local simp] StrictNestedSmoothJordanExhaustion.closedBall_domain_closure_carrier
attribute [local simp] StrictNestedSmoothJordanExhaustion.closedBall_domain_frontier_carrier
attribute [local simp] crouzeixPolynomialBoundaryPhaseTransform_zero
attribute [local simp] crouzeixPolynomialScalarCompanionBoundaryValue_zero
attribute [local simp] crouzeixPolynomialScalarCompanionDeriv_zero
attribute [local simp] crouzeixPolynomialScalarCompanionRegularized_zero
attribute [local simp] crouzeixPolynomialScalarCompanion_zero
attribute [local simp] mem_numericalRange
attribute [local simp] smoothSupportDirectionalLinearMap_apply



set_option autoImplicit false
open Complex Metric Set
open scoped ContDiff
theorem _root_.solution
    (h : ℝ → ℝ) (theta : ℝ) :
    smoothSupportCurve h theta ∉ smoothSupportOpenEnvelope h := by
  intro hz
  obtain ⟨eps, heps, hepsSub⟩ :=
    Metric.isOpen_iff.mp (isOpen_smoothSupportOpenEnvelope h)
      (smoothSupportCurve h theta) hz
  let w : ℂ := smoothSupportCurve h theta +
    (eps / 2) • smoothSupportUnitNormal theta
  have hwball : w ∈ ball (smoothSupportCurve h theta) eps := by
    rw [mem_ball, dist_eq_norm]
    dsimp only [w]
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    unfold smoothSupportUnitNormal
    rw [norm_circleMap_zero, abs_one, mul_one]
    linarith
  have hwclosed : w ∈ smoothSupportClosedEnvelope h :=
    interior_subset (hepsSub hwball)
  have hwdir := hwclosed theta
  have hself := polytopeDirectionalValue_smoothSupportCurve_self h theta
  have hwdirEq : polytopeDirectionalValue w theta = h theta + eps / 2 := by
    dsimp only [w]
    rw [← smoothSupportDirectionalLinearMap_apply,
      map_add, map_smul, smoothSupportDirectionalLinearMap_apply,
      smoothSupportDirectionalLinearMap_apply,
      polytopeDirectionalValue_smoothSupportUnitNormal_self,
      hself]
    simp only [smul_eq_mul, mul_one]
  rw [hwdirEq] at hwdir
  linarith
