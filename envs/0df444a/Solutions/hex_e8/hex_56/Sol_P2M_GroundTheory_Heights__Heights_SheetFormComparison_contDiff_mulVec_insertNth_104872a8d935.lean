-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SheetFormComparison_contDiff_mulVec_insertNth_104872a8d935
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:51:34.712921+00:00
-- url     : https://prove2.me/submissions/fef7dc96-4c88-4f42-819e-2cbb9fc12a4e

import Mathlib
import Definitions.hex_b5.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSheetFormCompare
import Definitions.hex_12.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PTubeFormCompare
import Definitions.hex_3d.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PlaneIdealTwoOne
import Definitions.hex_5e.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BergmanProjective
import Definitions.hex_ee.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetFormCompare
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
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
open Matrix Filter Topology ReciprocityTheory.AnForm ComplexSets
open scoped ContDiff ComplexOrder
noncomputable section
open GroundTheory.Heights₂.Heights.SheetFormComparison
namespace GroundTheory.Heights₂.Heights.SheetFormComparison
theorem _root_.solution {N : ℕ} (T : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (i : Fin (N + 1)) :
    ContDiff ℝ ∞ (fun z : Fin N → ℂ => T *ᵥ (Fin.insertNth i (1 : ℂ) z : Fin (N + 1) → ℂ)) := by
  have hv : ContDiff ℝ ∞ (fun z : Fin N → ℂ => (Fin.insertNth i (1 : ℂ) z : Fin (N + 1) → ℂ)) := by
    refine contDiff_pi.2 fun b => ?_
    obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove i b
    · simp only [Fin.insertNth_apply_same]
      exact contDiff_const
    · simp only [Fin.insertNth_apply_succAbove]
      exact contDiff_apply ℝ ℂ j
  refine contDiff_pi.2 fun a => ?_
  simp only [Matrix.mulVec, dotProduct]
  exact ContDiff.sum fun b _ => contDiff_const.mul (contDiff_pi.1 hv b)
end GroundTheory.Heights₂.Heights.SheetFormComparison
