-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_hessC_add_sum_log_4626cd9bf1b6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:55:16.95076+00:00
-- url     : https://prove2.me/submissions/e057578e-e4c7-40c0-b9a5-905ada3ec696

import Mathlib
import Definitions.hex_51.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StSegreSheetFormCompare
import Definitions.hex_ee.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetFormCompare
import Definitions.hex_03.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSegreSheetFormCompare
import Theorems.hex_c6.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_hessC_finset_sum_4a5420510f65
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_01.hex_ee.Thm_P2M_GroundTheory_Heights__Heights_IsDegZeroSmooth_mul_ac2f2d59f4e1
import Theorems.hex_45.hex_7b.Thm_P2M_ReciprocityTheory_AnForm_M_hessC_const_mul__03a5d330ff52
import Theorems.hex_ec.hex_f5.Thm_ReciprocityTheory_AnForm_A_hessC_add
import Theorems.hex_3b.hex_d3.Thm_ReciprocityTheory_AnForm_A_hessC_log_norm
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
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open Matrix Filter Topology ReciprocityTheory.AnForm
open ReciprocityTheory.AnForm.A (jacC)
open ReciprocityTheory.ChartRestriction.G.Geo (HermLine IsSmoothHerm pot segre)
open scoped ContDiff ComplexOrder
noncomputable section
open GroundTheory.Heights₂.Heights.SegreSheetFormComparison
namespace GroundTheory.Heights₂.Heights.SegreSheetFormComparison
theorem _root_.solution {D : ℕ} {α : Type*} (s : Finset α) (φ : (Fin D → ℂ) → ℝ) (c : α → ℝ)
    (g : α → (Fin D → ℂ) → ℂ) (z : Fin D → ℂ) (hφ : ContDiffAt ℝ 2 φ z) (hg : ∀ a, AnalyticAt ℂ (g a) z)
    (hz : ∀ a, g a z ≠ 0) :
    hessC (fun w => φ w + ∑ a ∈ s, c a * Real.log ‖g a w‖) z = hessC φ z := by
  have hc : ∀ a, ContDiffAt ℝ 2 (fun w => c a * Real.log ‖g a w‖) z := fun a =>
    contDiffAt_const.mul ((((hg a).contDiffAt (n := 2)).restrict_scalars ℝ).norm ℝ (hz a) |>.log
      (norm_ne_zero_iff.2 (hz a)))
  rw [ReciprocityTheory.AnForm.A.hessC_add _ _ z hφ (ContDiffAt.sum fun a _ => hc a),
    hessC_finset_sum s _ z fun a _ => hc a]
  simp [ReciprocityTheory.AnForm.M.hessC_const_mul', ReciprocityTheory.AnForm.A.hessC_log_norm _ z (hg _) (hz _)]
end GroundTheory.Heights₂.Heights.SegreSheetFormComparison
