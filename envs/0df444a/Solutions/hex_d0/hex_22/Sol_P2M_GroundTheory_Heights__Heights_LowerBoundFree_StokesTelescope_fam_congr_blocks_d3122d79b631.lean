-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_fam_congr_blocks_d3122d79b631
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:06:22.019164+00:00
-- url     : https://prove2.me/submissions/70af47c6-1071-4423-a8fe-cbd0539e6088

import Mathlib
import Definitions.hex_2d.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsStokesStep
import Definitions.hex_eb.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ATeleSt
import Definitions.hex_9c.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PStokesTelescope
import Theorems.hex_18.hex_82.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_ptsIntegral_congr_g_b177ac423d05
import Theorems.hex_a7.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_ptsIntegral_zero_g_a6c3a8a28175
import Theorems.hex_83.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_blockInd_smooth_4ff32a99a14c
import Theorems.hex_d1.hex_97.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_StokesTelescope_fam_degZero_ff14df3609b4
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_bb.hex_f6.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_fam_degZero
import Theorems.hex_83.hex_b4.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_tele_herm_ext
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
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open GroundTheory.Heights₂.Heights.LowerBoundFree.StokesTelescope
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {I : Ideal (MRing ι) → (n : ℕ) → (Fin n → HermLine ι) → ℝ}
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.StokesTelescope
theorem _root_.solution (hI : IsIntersectionFamily I) {P : Ideal (MRing ι)} {n : ℕ} (hP : IsArithVar P (n + 1))
    (L : Fin n → HermLine ι) (hL : ∀ j, IsSmoothHerm (L j)) {X Y : HermLine ι} (hX : IsSmoothHerm X)
    (hY : IsSmoothHerm Y) (ha : X.a = Y.a) (hh : ∀ z, (∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) → X.h z = Y.h z) :
    I P (n + 1) (Fin.snoc L X) = I P (n + 1) (Fin.snoc L Y) := by
  have hT : I P (n + 1) (Fin.snoc L blockInd) = 0 := by
    rw [fam_degZero hI hP L hL blockInd blockInd_smooth rfl,
      ptsIntegral_congr_g P _ (g' := fun _ => 0) (fun z hz => by simp [blockInd, hz.1])]
    exact ptsIntegral_zero_g P _
  have hXT : X.tensor blockInd = Y.tensor blockInd := by
    apply tele_herm_ext
    · show X.a + 0 = Y.a + 0
      rw [ha]
    · funext z
      show X.h z * blockInd.h z = Y.h z * blockInd.h z
      by_cases hz : ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0
      · rw [hh z hz]
      · simp [blockInd, hz]
  have hx := hI.2.1 P n L X blockInd hP hL hX blockInd_smooth
  have hy := hI.2.1 P n L Y blockInd hP hL hY blockInd_smooth
  rw [hXT, hT, add_zero] at hx
  rw [hT, add_zero] at hy
  rw [← hx, hy]
end GroundTheory.Heights₂.Heights.LowerBoundFree.StokesTelescope
