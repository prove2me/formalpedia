-- Prove2me | solution 1 for image_neg_star_centeredNumericalRadiusMinimizers_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T15:43:02.653917+00:00
-- url     : https://prove2.me/submissions/cef36227-2d1d-4e42-8f1d-2953dfd8ab5a

import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact
import Definitions.hex_48.hex_58.Def_Operator_NumericalRange_Affine
import Definitions.hex_84.hex_20.Def_Operator_NumericalRange_RadiusAdjoint
import Definitions.hex_47.hex_e9.Def_Operator_NumericalRange_RadiusAffine
import Theorems.hex_00.hex_07.Thm_numericalRadius_one
import Theorems.hex_ec.hex_1f.Thm_numericalRadius_smul_one
import Theorems.hex_22.hex_b1.Thm_centeredNumericalRadiusMinimizers_neg
import Theorems.hex_2f.hex_4c.Thm_centeredNumericalRadiusMinimizers_zero
import Theorems.hex_41.hex_2a.Thm_centeredNumericalRadiusMinimizers_smul_one
import Theorems.hex_97.hex_24.Thm_star_mem_centeredNumericalRadiusMinimizers_iff
import Theorems.hex_dd.hex_f3.Thm_neg_star_mem_centeredNumericalRadiusMinimizers_iff
import Theorems.hex_d4.hex_c5.Thm_mem_numericalRange
import Theorems.hex_25.hex_e5.Thm_numericalRadiusSeminorm_apply
import Theorems.hex_ba.hex_94.Thm_numericalRadius_adjoint
import Theorems.hex_4e.hex_1b.Thm_numericalRadius_neg
import Theorems.hex_50.hex_fe.Thm_numericalRange_scalar
import Theorems.hex_fb.hex_77.Thm_numericalRange_zero
attribute [local simp] mem_numericalRange
attribute [local simp] numericalRadiusSeminorm_apply
attribute [local simp] numericalRadius_adjoint
attribute [local simp] numericalRadius_neg
attribute [local simp] numericalRange_scalar
attribute [local simp] numericalRange_zero


attribute [local simp] numericalRadius_one
attribute [local simp] numericalRadius_smul_one
attribute [local simp] centeredNumericalRadiusMinimizers_neg
attribute [local simp] centeredNumericalRadiusMinimizers_zero
attribute [local simp] centeredNumericalRadiusMinimizers_smul_one
attribute [local simp] star_mem_centeredNumericalRadiusMinimizers_iff
attribute [local simp] neg_star_mem_centeredNumericalRadiusMinimizers_iff

set_option autoImplicit false
open Filter
open ContinuousLinearMap
open scoped InnerProductSpace InnerProduct
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [Nontrivial E]
omit [Nontrivial E]
theorem _root_.solution
    [CompleteSpace E] (A : E →L[ℂ] E)
    (hA : A ∈ skewAdjoint (E →L[ℂ] E)) :
    (fun c : ℂ => -star c) '' centeredNumericalRadiusMinimizers A =
      centeredNumericalRadiusMinimizers A := by
  ext c
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact (neg_star_mem_centeredNumericalRadiusMinimizers_iff A hA d).2 hd
  · intro hc
    refine ⟨-star c,
      (neg_star_mem_centeredNumericalRadiusMinimizers_iff A hA c).2 hc, ?_⟩
    simp only [star_neg, star_star, neg_neg]
