-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_SphereMoment_moment_19f65f0707ad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T20:38:50.514883+00:00
-- url     : https://prove2.me/submissions/4e36a4c2-94cc-48f8-9a85-39fd7e13fd54

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_95.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PSphereMoment
import Theorems.hex_db.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_SphereMoment_exists_unit_cc958a7a83c5
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open MeasureTheory
open scoped InnerProductSpace
noncomputable section
namespace GroundTheory.Heights₂.Heights.FlagBundles
namespace SphereMoment
theorem _root_.solution (h0 : SphereHeightUniform.Statement) (a : E3) (k : ℕ) :
    ∫ n, ⟪a, (n : E3)⟫_ℝ ^ k ∂sphereMeasure =
      ‖a‖ ^ k * (2⁻¹ * ((1 - (-1 : ℝ) ^ (k + 1)) / (k + 1))) := by
  obtain ⟨u, hu, ha⟩ := SphereMoment.exists_unit a
  have hc : Continuous fun n : Sphere2 => ⟪u, (n : E3)⟫_ℝ :=
    continuous_const.inner continuous_subtype_val
  calc ∫ n, ⟪a, (n : E3)⟫_ℝ ^ k ∂sphereMeasure
      = ∫ n, ‖a‖ ^ k * ⟪u, (n : E3)⟫_ℝ ^ k ∂sphereMeasure := by
        simp_rw [ha, mul_pow]
    _ = ‖a‖ ^ k * ∫ n, ⟪u, (n : E3)⟫_ℝ ^ k ∂sphereMeasure := integral_const_mul _ _
    _ = ‖a‖ ^ k * ∫ t, t ^ k ∂(sphereMeasure.map fun n : Sphere2 => ⟪u, (n : E3)⟫_ℝ) := by
        rw [integral_map hc.measurable.aemeasurable
          (continuous_pow k).aestronglyMeasurable]
    _ = ‖a‖ ^ k * (2⁻¹ * ((1 - (-1 : ℝ) ^ (k + 1)) / (k + 1))) := by
        rw [h0 u hu, integral_smul_measure, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le (by norm_num), integral_pow]
        simp [smul_eq_mul]
end SphereMoment
end GroundTheory.Heights₂.Heights.FlagBundles
