-- Prove2me | solution 1 for NRR.ConvexSubbody.mem_of_hausdorffDist_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:16:40.122157+00:00
-- url     : https://prove2.me/submissions/a5aad2e5-3f62-4cbd-ad71-3d15d6cd8143

import Mathlib
import Definitions.hex_40.hex_81.Def_NRR_BodySpace_ConvexClosed
import Definitions.hex_c4.hex_e0.Def_NRR_BodySpace_MembershipStability
import Theorems.hex_65.hex_61.Thm_NRR_ConvexSubbody_exists_separating_unit
import Theorems.hex_63.hex_47.Thm_NRR_ConvexSubbody_body_carrier
import Theorems.hex_8c.hex_c7.Thm_NRR_ConvexSubbody_coe_to_set
import Theorems.hex_11.hex_36.Thm_NRR_ConvexSubbody_toNonemptyCompacts_carrier
import Theorems.hex_dc.hex_9b.Thm_NRR_Geometry_ConvexBody_closure_eq
import Theorems.hex_cd.hex_d2.Thm_NRR_Geometry_ConvexBody_coe_mk
import Theorems.hex_4c.hex_6a.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_carrier
import Theorems.hex_9f.hex_19.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_id
import Theorems.hex_64.hex_64.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_symm
import Theorems.hex_60.hex_ab.Thm_NRR_Geometry_ConvexBody_isBounded
import Theorems.hex_aa.hex_2e.Thm_NRR_Geometry_ConvexBody_mem_carrier
import Theorems.hex_81.hex_90.Thm_NRR_Geometry_ConvexBody_mem_coe
import Theorems.hex_e9.hex_a3.Thm_NRR_Geometry_ConvexBody_mem_imageLinearEquiv
import Theorems.hex_24.hex_54.Thm_NRR_Geometry_ConvexBody_mem_preimageLinearEquiv
import Theorems.hex_7e.hex_74.Thm_NRR_Geometry_ConvexBody_mem_scalePos
import Theorems.hex_54.hex_ae.Thm_NRR_Geometry_ConvexBody_preimageLinearEquiv_carrier
import Theorems.hex_d1.hex_97.Thm_NRR_Geometry_ConvexBody_scalePos_carrier
import Theorems.hex_58.hex_c1.Thm_NRR_Geometry_ConvexBody_scalePos_one
import Theorems.hex_c7.hex_0b.Thm_NRR_Geometry_ConvexBody_supportFunction_scalePos
import Theorems.hex_b9.hex_cb.Thm_NRR_Geometry_ConvexBody_supportFunction_smul_direction_of_nonneg
import Theorems.hex_60.hex_88.Thm_NRR_Geometry_ConvexBody_supportFunction_translate
import Theorems.hex_61.hex_b9.Thm_NRR_Geometry_ConvexBody_supportFunction_zero_direction
import Theorems.hex_e9.hex_5c.Thm_NRR_Geometry_ConvexBody_toMathlib_carrier
import Theorems.hex_a3.hex_85.Thm_NRR_Geometry_ConvexBody_widthFunction_def
import Theorems.hex_64.hex_2c.Thm_NRR_Geometry_ConvexBody_widthFunction_neg
import Theorems.hex_49.hex_5e.Thm_NRR_Geometry_ConvexBody_widthFunction_zero
import Theorems.hex_95.hex_d4.Thm_NRR_Geometry_circleVec_one_coord
import Theorems.hex_4f.hex_5c.Thm_NRR_Geometry_circleVec_zero_coord
import Theorems.hex_3a.hex_41.Thm_NRR_Geometry_norm_circleVec
import Theorems.hex_a8.hex_8f.Thm_NRR_SolidConvexBody_coe_ofConvexBody
attribute [local simp] NRR.ConvexSubbody.body_carrier
attribute [local simp] NRR.ConvexSubbody.coe_to_set
attribute [local simp] NRR.ConvexSubbody.toNonemptyCompacts_carrier
attribute [local simp] NRR.Geometry.ConvexBody.closure_eq
attribute [local simp] NRR.Geometry.ConvexBody.coe_mk
attribute [local simp] NRR.Geometry.ConvexBody.imageLinearEquiv_carrier
attribute [local simp] NRR.Geometry.ConvexBody.imageLinearEquiv_id
attribute [local simp] NRR.Geometry.ConvexBody.imageLinearEquiv_symm
attribute [local simp] NRR.Geometry.ConvexBody.mem_carrier
attribute [local simp] NRR.Geometry.ConvexBody.mem_coe
attribute [local simp] NRR.Geometry.ConvexBody.mem_imageLinearEquiv
attribute [local simp] NRR.Geometry.ConvexBody.mem_preimageLinearEquiv
attribute [local simp] NRR.Geometry.ConvexBody.mem_scalePos
attribute [local simp] NRR.Geometry.ConvexBody.preimageLinearEquiv_carrier
attribute [local simp] NRR.Geometry.ConvexBody.scalePos_carrier
attribute [local simp] NRR.Geometry.ConvexBody.scalePos_one
attribute [local simp] NRR.Geometry.ConvexBody.supportFunction_scalePos
attribute [local simp] NRR.Geometry.ConvexBody.supportFunction_smul_direction_of_nonneg
attribute [local simp] NRR.Geometry.ConvexBody.supportFunction_translate
attribute [local simp] NRR.Geometry.ConvexBody.supportFunction_zero_direction
attribute [local simp] NRR.Geometry.ConvexBody.toMathlib_carrier
attribute [local simp] NRR.Geometry.ConvexBody.widthFunction_def
attribute [local simp] NRR.Geometry.ConvexBody.widthFunction_neg
attribute [local simp] NRR.Geometry.ConvexBody.widthFunction_zero
attribute [local simp] NRR.Geometry.circleVec_one_coord
attribute [local simp] NRR.Geometry.circleVec_zero_coord
attribute [local simp] NRR.Geometry.norm_circleVec
attribute [local simp] NRR.SolidConvexBody.coe_ofConvexBody



set_option autoImplicit true
open MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}
namespace NRR.ConvexSubbody
theorem _root_.solution {D E : Set Plane} (hDconv : Convex ℝ D)
    (hDcomp : IsCompact D) (hDne : D.Nonempty)
    (hEbdd : Bornology.IsBounded E) (hEne : E.Nonempty)
    {x : Plane} {ε : ℝ} (hε : 0 < ε) (hball : Metric.closedBall x ε ⊆ E)
    (hdist : Metric.hausdorffDist D E < ε) : x ∈ D := by
  by_contra hx;
  -- By `exists_separating_unit hDconv hDcomp hDne hx`, obtain a unit vector `u` (`‖u‖ = 1`) with `∀ y ∈ D, ⟪y, u⟫ ≤ ⟪x, u⟫`.
  obtain ⟨u, hu⟩ : ∃ u : Plane, ‖u‖ = 1 ∧ ∀ y ∈ D, ⟪y, u⟫ ≤ ⟪x, u⟫ :=
    exists_separating_unit hDconv hDcomp hDne hx
  -- Let `z := x + ε • u`. Then `dist z x = ‖z - x‖ = ‖ε • u‖ = |ε| * ‖u‖ = ε`, so `z ∈ Metric.closedBall x ε`, hence `z ∈ E` by `hball`.
  set z : Plane := x + ε • u
  have hz : z ∈ E := by
    refine' hball _;
    simp only [z, Metric.mem_closedBall, dist_self_add_left]
    rw [norm_smul, Real.norm_of_nonneg hε.le, hu.1, mul_one]
  -- Since `z ∈ E`, `Metric.infDist z D ≤ Metric.hausdorffDist E D` (via `Metric.infDist_le_hausdorffDist_of_mem`, using symmetry of hausdorffEDist finiteness), and `Metric.hausdorffDist E D = Metric.hausdorffDist D E` by `Metric.hausdorffDist_comm`. So `Metric.infDist z D < ε` by `hdist`.
  have h_infDist_z_D : Metric.infDist z D < ε := by
    have h_ne_top : Metric.hausdorffEDist E D ≠ ⊤ :=
      Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hEne hDne hEbdd hDcomp.isBounded
    have h_le := Metric.infDist_le_hausdorffDist_of_mem hz h_ne_top
    rw [Metric.hausdorffDist_comm] at h_le
    exact lt_of_le_of_lt h_le hdist
  obtain ⟨ w, hw₁, hw₂ ⟩ := hDcomp.exists_infDist_eq_dist hDne z;
  -- Compute the inner product with `u`: `⟪z - w, u⟫ = ⟪x, u⟫ + ε * ⟪u, u⟫ - ⟪w, u⟫ = ⟪x, u⟫ + ε - ⟪w, u⟫` (since `⟪u, u⟫ = ‖u‖^2 = 1`). Using `⟪w, u⟫ ≤ ⟪x, u⟫` from step 1, this gives `⟪z - w, u⟫ ≥ ε`.
  have h_inner : ⟪z - w, u⟫ ≥ ε := by
    simp +zetaDelta at *;
    simp_all +decide [ inner_add_left, inner_sub_left, inner_smul_left ];
    linarith [ hu.2 w hw₁ ];
  -- But by Cauchy–Schwarz, `⟪z - w, u⟫ ≤ ‖z - w‖ * ‖u‖ = ‖z - w‖ = dist z w < ε`. This contradicts step 6.
  have h_cauchy_schwarz : ⟪z - w, u⟫ ≤ ‖z - w‖ * ‖u‖ := by
    exact real_inner_le_norm _ _;
  simp_all +decide [ dist_eq_norm ];
  linarith
end NRR.ConvexSubbody
