-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_dvd_of_mem_pair_d512b4969d1f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:43:59.282315+00:00
-- url     : https://prove2.me/submissions/31deddab-85df-487d-aaf4-bd73e13b4abb

import Mathlib
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_12.hex_36.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenSESStep
import Definitions.hex_27.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChartNakayamaGenAgree
import Theorems.hex_94.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChartNakayamaGen_chartMon_add_23d7d85faed2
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.ChartNakayamaGen
set_option linter.unusedSectionVars false
variable {S : Type} [CommRing S] {K : Type} [Fintype K] [LinearOrder K] {ι : K → Type}
  [∀ k, Fintype (ι k)] [∀ k, LinearOrder (ι k)]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ChartNakayamaGen
theorem _root_.solution {c c' : ∀ k, ι k} {v : MRingOver S ι}
    (hv : v ∈ KH.cellMon S (fun k => ({c k, c' k} : Finset (ι k)))) :
    ∃ e : ℕ, v ∣ chartMon c (fun _ => e) * chartMon c' (fun _ => e) := by
  classical
  induction hv using Submonoid.closure_induction with
  | mem f hf =>
    obtain ⟨k, i, hi, rfl⟩ := hf
    refine ⟨1, ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · have h : (X ⟨k, c k⟩ : MRingOver S ι) ∣ chartMon c (fun _ => 1) := by
        simpa [chartMon] using
          Finset.dvd_prod_of_mem (fun l => (X ⟨l, c l⟩ : MRingOver S ι)) (Finset.mem_univ k)
      exact h.mul_right _
    · rw [Finset.mem_singleton.mp hi]
      have h : (X ⟨k, c' k⟩ : MRingOver S ι) ∣ chartMon c' (fun _ => 1) := by
        simpa [chartMon] using
          Finset.dvd_prod_of_mem (fun l => (X ⟨l, c' l⟩ : MRingOver S ι)) (Finset.mem_univ k)
      exact h.mul_left _
  | one => exact ⟨0, one_dvd _⟩
  | mul f g _ _ hf hg =>
    obtain ⟨e, he⟩ := hf
    obtain ⟨e', he'⟩ := hg
    refine ⟨e + e', ?_⟩
    have h : chartMon (S := S) c (fun _ => e + e') * chartMon c' (fun _ => e + e') =
        (chartMon c (fun _ => e) * chartMon c' (fun _ => e)) *
          (chartMon c (fun _ => e') * chartMon c' (fun _ => e')) := by
      rw [show (fun _ : K => e + e') = (fun _ => e) + (fun _ => e') from rfl, chartMon_add, chartMon_add]
      ring
    rw [h]
    exact mul_dvd_mul he he'
end GroundTheory.Heights₂.Heights.HilbertSamuel.ChartNakayamaGen
