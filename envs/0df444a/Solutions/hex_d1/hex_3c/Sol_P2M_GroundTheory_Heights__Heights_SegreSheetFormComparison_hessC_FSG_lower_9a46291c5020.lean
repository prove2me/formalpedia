-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_hessC_FSG_lower_9a46291c5020
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:23:38.02613+00:00
-- url     : https://prove2.me/submissions/ca2cfdad-4810-4d4e-bbc7-9c3a1249214c

import Mathlib
import Definitions.hex_51.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StSegreSheetFormCompare
import Definitions.hex_ee.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetFormCompare
import Definitions.hex_03.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PSegreSheetFormCompare
import Theorems.hex_c6.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_hessC_finset_sum_4a5420510f65
import Theorems.hex_07.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_SegreSheetFormComparison_sum_jacC_blk_ce6c0e9432b6
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjFS_levi_logPot_nonneg_d44540ed0ab6
import Theorems.hex_01.hex_ee.Thm_P2M_GroundTheory_Heights__Heights_IsDegZeroSmooth_mul_ac2f2d59f4e1
import Theorems.hex_1d.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_SheetFormComparison_contDiff_logPot_4747b6500dcc
import Theorems.hex_b0.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_SheetFormComparison_posSemidef_hessC_logPot_sub_1f466ee84d9a
import Theorems.hex_45.hex_7b.Thm_P2M_ReciprocityTheory_AnForm_M_hessC_const_mul__03a5d330ff52
import Theorems.hex_9d.hex_88.Thm_ReciprocityTheory_AnForm_A_hessC_comp
import Theorems.hex_df.hex_55.Thm_ReciprocityTheory_AnForm_M_hessC_posSemidef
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
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable (jj : (k : K) → ι k)
omit [DecidableEq K]
namespace GroundTheory.Heights₂.Heights.SegreSheetFormComparison
theorem _root_.solution (t : Fin (NN ι) → ℂ) (ht : ‖t‖ ≤ 1) :
    ((((2 * (1 + NN ι : ℝ) ^ 2 : ℝ)) : ℂ) • hessC (FSG ι) t - 1).PosSemidef := by
  set m : ℝ := (1 + NN ι : ℝ) ^ 2 with hm
  have hlp : ∀ k, ContDiffAt ℝ 2 (HilbertSamuel.ProjFS.logPot (N := nk ι k)) (blk ι k t) := fun k =>
    ((SheetFormComparison.contDiff_logPot _).of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt
  have hH : hessC (FSG ι) t = ∑ k, ((1 / 2 : ℝ) : ℂ) • ((jacC (⇑(blk ι k)) t)ᵀ *
      hessC HilbertSamuel.ProjFS.logPot (blk ι k t) * (jacC (⇑(blk ι k)) t).map (starRingEnd ℂ)) := by
    rw [show FSG ι = fun t => ∑ k, (1 / 2 : ℝ) * HilbertSamuel.ProjFS.logPot (blk ι k t) from rfl,
      hessC_finset_sum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [ReciprocityTheory.AnForm.M.hessC_const_mul',
        show (fun w => HilbertSamuel.ProjFS.logPot (blk ι k w)) = HilbertSamuel.ProjFS.logPot ∘ ⇑(blk ι k) from rfl,
        ReciprocityTheory.AnForm.A.hessC_comp _ _ t ((blk ι k).analyticAt t) (hlp k)]
    · intro k _
      exact contDiffAt_const.mul ((hlp k).comp t ((blk ι k).contDiff.restrict_scalars ℝ).contDiffAt)
  have hnk : ∀ k, (nk ι k : ℝ) ≤ NN ι := fun k => by
    have : NN ι = ∑ k, nk ι k := by simp [NN, Fintype.card_sigma]
    rw [this]
    exact_mod_cast Finset.single_le_sum (f := fun k => nk ι k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  have hP1 : ∀ k, (((m : ℝ) : ℂ) • hessC HilbertSamuel.ProjFS.logPot (blk ι k t) - 1).PosSemidef := fun k => by
    have hb : ‖blk ι k t‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun r => by
      simp only [blk, ContinuousLinearMap.pi_apply, ContinuousLinearMap.proj_apply]
      exact (norm_le_pi_norm t _).trans ht
    have h1 := SheetFormComparison.posSemidef_hessC_logPot_sub hb
    have h0 : (hessC (HilbertSamuel.ProjFS.logPot (N := nk ι k)) (blk ι k t)).PosSemidef :=
      ReciprocityTheory.AnForm.M.hessC_posSemidef _ _ (hlp k)
        (fun w => HilbertSamuel.ProjFS.levi_logPot_nonneg _ w)
    have hd : (0 : ℂ) ≤ ((m - (1 + nk ι k : ℝ) ^ 2 : ℝ) : ℂ) := Complex.zero_le_real.2 (by
      rw [hm, sub_nonneg]
      have := hnk k
      have h0 : (0 : ℝ) ≤ nk ι k := Nat.cast_nonneg _
      nlinarith)
    have e1 : ((m : ℝ) : ℂ) • hessC HilbertSamuel.ProjFS.logPot (blk ι k t) - 1 =
        ((m - (1 + nk ι k : ℝ) ^ 2 : ℝ) : ℂ) • hessC HilbertSamuel.ProjFS.logPot (blk ι k t) +
          ((((1 + nk ι k : ℝ) ^ 2 : ℝ) : ℂ) • hessC HilbertSamuel.ProjFS.logPot (blk ι k t) - 1) := by
      push_cast
      module
    rw [e1]
    exact (h0.smul hd).add h1
  have hBJ : ∀ k, ((jacC (⇑(blk ι k)) t).map (starRingEnd ℂ))ᴴ = (jacC (⇑(blk ι k)) t)ᵀ := fun k => by
    ext a b
    simp
  have key : (((2 * m : ℝ)) : ℂ) • hessC (FSG ι) t - 1 =
      ∑ k, ((jacC (⇑(blk ι k)) t).map (starRingEnd ℂ))ᴴ *
        (((m : ℝ) : ℂ) • hessC HilbertSamuel.ProjFS.logPot (blk ι k t) - 1) *
          (jacC (⇑(blk ι k)) t).map (starRingEnd ℂ) := by
    rw [hH, ← sum_jacC_blk t, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hBJ k, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    congr 2
    push_cast
    ring
  rw [key]
  exact Matrix.posSemidef_sum _ fun k _ => (hP1 k).conjTranspose_mul_mul_same _
end GroundTheory.Heights₂.Heights.SegreSheetFormComparison
