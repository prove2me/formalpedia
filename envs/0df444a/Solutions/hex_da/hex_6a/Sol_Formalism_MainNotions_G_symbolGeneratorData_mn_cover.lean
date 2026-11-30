-- Prove2me | solution 1 for Formalism.MainNotions.G.symbolGeneratorData.mn_cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T09:48:23.494052+00:00
-- url     : https://prove2.me/submissions/70342559-c79e-4bb5-a85a-659c6b6b8094

import Definitions.hex_ce.hex_f8.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_FixedSymbolFactorIntegral
import Definitions.hex_1a.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_PathWeight_LeadingDepthOneMemClosure
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_b2.hex_0a.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_frame_row_monotone
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.symbolGeneratorData
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
namespace Formalism.MainNotions.G.symbolGeneratorData
theorem _root_.solution {n' r : ℕ} [NeZero n'] (F : Frames n' r) (L₁ N₁ : ℕ) (hV : F.Valid L₁ N₁) (hr : 1 ≤ r) (x : ℤ)
    (hx : posOf n' x ∈ F.TT) : ∃ j : ℤ, x ∈ F.letters j ∧ ¬ F.IsW j x := by
  have hstep : ∀ j, F.fr j (r - 1) < F.fr (j + 1) (r - 1) := fun j =>
    lt_of_lt_of_le (hV.2.2.2.1 j) (frame_row_monotone F L₁ N₁ hV (j + 1) (r - 1) (by omega))
  have hup : ∀ t : ℕ, F.fr 0 (r - 1) + t ≤ F.fr (t : ℤ) (r - 1) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have := hstep t
      push_cast
      omega
  have hdn : ∀ t : ℕ, F.fr (-(t : ℤ)) (r - 1) + t ≤ F.fr 0 (r - 1) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have h := hstep (-((t + 1 : ℕ) : ℤ))
      have e : -((t + 1 : ℕ) : ℤ) + 1 = -(t : ℤ) := by push_cast; ring
      rw [e] at h
      push_cast at h ⊢
      omega
  obtain ⟨j, hj, hmin⟩ := Int.exists_least_of_bdd (P := fun j => x ≤ F.fr j (r - 1))
    ⟨min 0 (x - F.fr 0 (r - 1)), by
      intro j hj
      by_cases h0 : 0 ≤ j
      · exact le_trans (min_le_left _ _) h0
      · have h := hdn (-j).toNat
        have e : -(((-j).toNat : ℕ) : ℤ) = j := by omega
        rw [e] at h
        refine le_trans (min_le_right _ _) ?_
        omega⟩
    ⟨((x - F.fr 0 (r - 1)).toNat : ℤ), by
      have h := hup (x - F.fr 0 (r - 1)).toNat
      show x ≤ F.fr _ (r - 1)
      omega⟩
  have hnot : ¬ x ≤ F.fr (j - 1) (r - 1) := fun h => by
    have := hmin (j - 1) h
    omega
  refine ⟨j, ?_, hnot⟩
  unfold Frames.letters
  rw [Finset.mem_filter, Finset.mem_Icc]
  have h1 := frame_row_monotone F L₁ N₁ hV (j - 1) (r - 1) (by omega)
  exact ⟨⟨by omega, hj⟩, hx⟩
end Formalism.MainNotions.G.symbolGeneratorData
