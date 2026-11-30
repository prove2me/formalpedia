-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ForSecondHalf_NmSmallIntoFSProof_mon_mul_h_le_021c673bb2d5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:57:55.950377+00:00
-- url     : https://prove2.me/submissions/8cc8a4f4-b600-4c7b-bf74-b96441d267d3

import Mathlib
import Definitions.hex_29.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_StNmSmallIntoFS
import Definitions.hex_ff.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PConductor
import Definitions.hex_5a.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSecEq
import Definitions.hex_4e.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PMetricMaxComparison
import Definitions.hex_a0.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_PNmSmallIntoFS
import Theorems.hex_ff.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_NmSmallIntoFSProof_exists_max_coord_10e9d24c282b
import Theorems.hex_a6.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_NmSmallIntoFSProof_prod_le_fsH_pow_00fa2c4a48e9
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_6a.hex_97.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBounded_eval_chartMon_539d165d736d
import Theorems.hex_56.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_ProjDegreePositive_pos_6be530f4ed5d
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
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
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ForSecondHalf
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry GroundTheory.Heights₂.Heights.HilbertSamuel MvPolynomial
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionBounded
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.ForSecondHalf.NmSmallIntoFSProof
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.ForSecondHalf.NmSmallIntoFSProof
theorem _root_.solution (A : HermLine ι) {CA : ℝ} (hCA0 : 0 ≤ CA)
    (hCA : ∀ z : (Σ k, ι k) → ℂ, (∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) →
      A.h z ≤ CA * (HermLine.ofMetrics (fun k => maxMetric ℂ (ι k)) A.a).h z)
    (M : ℕ) (e : K → ℕ) (he : ∀ k, (e k : ℤ) = M - A.a k) (i₀ : ∀ k, ι k) {z : (Σ k, ι k) → ℂ}
    (hz : ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) :
    ‖eval z (map (Int.castRingHom ℂ) (chartMon i₀ e))‖ * A.h z ≤ CA * (fsH ι).h z ^ M := by
  obtain ⟨c, hc⟩ := exists_max_coord z hz
  have hν : ∀ k, 0 < ‖z ⟨k, c k⟩‖ := fun k => by
    obtain ⟨i, hi⟩ := hz k
    exact lt_of_lt_of_le (norm_pos_iff.2 hi) (hc k i)
  have hsup : ∀ k, (maxMetric ℂ (ι k)).ρ (fun i => z ⟨k, i⟩) = ‖z ⟨k, c k⟩‖ := fun k =>
    le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => hc k i)
      (norm_le_pi_norm (fun i => z ⟨k, i⟩) (c k))
  have hA : A.h z ≤ CA * ∏ k, ‖z ⟨k, c k⟩‖ ^ A.a k := by
    have := hCA z hz
    simp only [HermLine.ofMetrics, hsup] at this
    exact this
  have hm : ‖eval z (map (Int.castRingHom ℂ) (chartMon i₀ e))‖ ≤ ∏ k, ‖z ⟨k, c k⟩‖ ^ e k := by
    rw [eval_chartMon, norm_prod]
    exact Finset.prod_le_prod (fun k _ => norm_nonneg _) fun k _ => by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hc k _) _
  have hprod : (∏ k, ‖z ⟨k, c k⟩‖ ^ e k) * ∏ k, ‖z ⟨k, c k⟩‖ ^ A.a k = ∏ k, ‖z ⟨k, c k⟩‖ ^ M := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hν k).ne']
    congr 1
    rw [he k]
    ring
  calc ‖eval z (map (Int.castRingHom ℂ) (chartMon i₀ e))‖ * A.h z
      ≤ (∏ k, ‖z ⟨k, c k⟩‖ ^ e k) * (CA * ∏ k, ‖z ⟨k, c k⟩‖ ^ A.a k) :=
        mul_le_mul hm hA (A.pos z hz).le (Finset.prod_nonneg fun k _ => pow_nonneg (norm_nonneg _) _)
    _ = CA * ∏ k, ‖z ⟨k, c k⟩‖ ^ M := by rw [← hprod]; ring
    _ ≤ CA * (fsH ι).h z ^ M := mul_le_mul_of_nonneg_left (prod_le_fsH_pow z c M) hCA0
end GroundTheory.Heights₂.Heights.ForSecondHalf.NmSmallIntoFSProof
