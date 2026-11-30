-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.widthFunction_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:18:04.526283+00:00
-- url     : https://prove2.me/submissions/71383a92-acd2-457d-9676-3be785f41e57

import Definitions.hex_a1.hex_df.Def_NRR_Geometry_ConvexBody_PlanarPerimeter
import Definitions.hex_31.hex_26.Def_NRR_Geometry_ConvexBody_PlanarPerimeterBasic
import Theorems.hex_dc.hex_9b.Thm_NRR_Geometry_ConvexBody_closure_eq
import Theorems.hex_cd.hex_d2.Thm_NRR_Geometry_ConvexBody_coe_mk
import Theorems.hex_4c.hex_6a.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_carrier
import Theorems.hex_9f.hex_19.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_id
import Theorems.hex_64.hex_64.Thm_NRR_Geometry_ConvexBody_imageLinearEquiv_symm
import Theorems.hex_93.hex_a8.Thm_NRR_Geometry_ConvexBody_inner_le_supportFunction
import Theorems.hex_83.hex_5a.Thm_NRR_Geometry_ConvexBody_interior_nonempty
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
import Theorems.hex_a3.hex_85.Thm_NRR_Geometry_ConvexBody_widthFunction_def
import Theorems.hex_64.hex_2c.Thm_NRR_Geometry_ConvexBody_widthFunction_neg
import Theorems.hex_49.hex_5e.Thm_NRR_Geometry_ConvexBody_widthFunction_zero
import Theorems.hex_95.hex_d4.Thm_NRR_Geometry_circleVec_one_coord
import Theorems.hex_4f.hex_5c.Thm_NRR_Geometry_circleVec_zero_coord
import Theorems.hex_3a.hex_41.Thm_NRR_Geometry_norm_circleVec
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
attribute [local simp] NRR.Geometry.ConvexBody.widthFunction_def
attribute [local simp] NRR.Geometry.ConvexBody.widthFunction_neg
attribute [local simp] NRR.Geometry.ConvexBody.widthFunction_zero
attribute [local simp] NRR.Geometry.circleVec_one_coord
attribute [local simp] NRR.Geometry.circleVec_zero_coord
attribute [local simp] NRR.Geometry.norm_circleVec



set_option autoImplicit true
open NRR NRR.Geometry
open Real MeasureTheory ConvexBody
namespace NRR.Geometry
namespace ConvexBody
theorem _root_.solution
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : ConvexBody E) {u : E} (hu : u ≠ 0) :
    0 < widthFunction K u := by
  -- Since $u \neq 0$, we can choose $x_0 \in \text{interior}(K)$.
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ ∈ interior (K : Set E), True := by
    exact ⟨ _, K.interior_nonempty.choose_spec, trivial ⟩;
  -- Since $x₀ \in \text{interior}(K)$, there exists $r > 0$ such that $B(x₀, r) \subseteq K$.
  obtain ⟨r, hr_pos, hr⟩ : ∃ r > 0, Metric.ball x₀ r ⊆ K.carrier := by
    exact Metric.mem_nhds_iff.1 ( mem_interior_iff_mem_nhds.1 hx₀.1 );
  -- Choose $t$ such that $0 < t < r$.
  obtain ⟨t, ht_pos, ht⟩ : ∃ t > 0, t < r ∧ t * ‖u‖ > 0 := by
    exact ⟨ r / 2, half_pos hr_pos, half_lt_self hr_pos, mul_pos ( half_pos hr_pos ) ( norm_pos_iff.mpr hu ) ⟩;
  -- Consider the points $x₀ + \frac{t}{‖u‖} u$ and $x₀ - \frac{t}{‖u‖} u$.
  set v := (t / ‖u‖) • u with hv_def
  have hv_mem : x₀ + v ∈ K.carrier ∧ x₀ - v ∈ K.carrier := by
    refine' ⟨ hr _, hr _ ⟩ <;> simp +decide [ *, norm_smul, abs_of_pos ];
  -- By definition of support function, we have:
  have h_support : K.supportFunction u ≥ inner ℝ (x₀ + v) u ∧ K.supportFunction (-u) ≥ inner ℝ (x₀ - v) (-u) := by
    exact ⟨ K.inner_le_supportFunction hv_mem.1, K.inner_le_supportFunction hv_mem.2 ⟩;
  simp_all +decide [ inner_add_left, inner_sub_left, inner_smul_left ];
  nlinarith [ show 0 < t / ‖u‖ * ‖u‖ ^ 2 by positivity, norm_pos_iff.mpr hu ]
end ConvexBody
end NRR.Geometry
