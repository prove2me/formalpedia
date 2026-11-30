-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_SphereMoment_exists_unit_cc958a7a83c5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T20:14:29.715716+00:00
-- url     : https://prove2.me/submissions/52be8ccb-429f-4f2f-89ad-de1d6cffc5e9

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_95.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PSphereMoment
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
theorem _root_.solution (a : E3) :
    ∃ u : E3, ‖u‖ = 1 ∧ ∀ n : E3, ⟪a, n⟫_ℝ = ‖a‖ * ⟪u, n⟫_ℝ := by
  by_cases h : a = 0
  · refine ⟨EuclideanSpace.single 0 1, by simp, fun n => by simp [h]⟩
  · have hna : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr h
    refine ⟨‖a‖⁻¹ • a, ?_, fun n => ?_⟩
    · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hna]
    · rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hna, one_mul]
end SphereMoment
end GroundTheory.Heights₂.Heights.FlagBundles
