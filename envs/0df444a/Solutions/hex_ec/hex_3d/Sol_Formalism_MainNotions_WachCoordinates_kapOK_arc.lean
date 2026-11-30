-- Prove2me | solution 1 for Formalism.MainNotions.WachCoordinates.kapOK_arc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:17:45.550415+00:00
-- url     : https://prove2.me/submissions/2f29e78b-730e-438e-9c30-8baa5f7ccbc5

import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_a3.hex_45.Def_Formalism_DistinguishedUnitIdeals_FinalArcProps
import Definitions.hex_a4.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExponentWindowSubsetShort
import Theorems.hex_69.hex_fe.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_cuts
import Theorems.hex_c5.hex_70.Thm_Formalism_MainNotions_WachCoordinates_cutsOf_ell
import Theorems.hex_00.hex_44.Thm_Formalism_MainNotions_WachCoordinates_kappa_exponent_le_valuation
import Theorems.hex_dd.hex_33.Thm_Formalism_MainNotions_WachCoordinates_vPP1_le_kapPar
import Theorems.hex_7e.hex_7f.Thm_Formalism_MainNotions_WachCoordinates_exponent_window_subset_short
import Theorems.hex_5d.hex_4d.Thm_Formalism_MainNotions_WachCoordinates_exponent_window_subset_long
import Theorems.hex_84.hex_e3.Thm_Formalism_MainNotions_WachCoordinates_central_window_mem_short
import Theorems.hex_16.hex_b0.Thm_Formalism_MainNotions_WachCoordinates_central_window_mem_long
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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


attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_cuts
attribute [local simp] Formalism.MainNotions.WachCoordinates.cutsOf_ell

set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates
open Formalism.ExponentWindows (Kind)
namespace Formalism.MainNotions.WachCoordinates
theorem _root_.solution (l g G S η h ell L : ℕ) (hG : G ≤ g) (hS : S ≤ g) (hη : η ≤ g) (hgh : g ≤ h)
    (kind : ℕ → Kind) (b : ℕ → ℕ) (hb : ∀ s, kind s ≠ Kind.thin → b s + S ≤ h) (hL : ell ≤ L)
    (t₀ t₁ : ℕ) (ht : ∀ s < ell, s ≠ t₀ → s ≠ t₁ → kind s = Kind.thin) :
    Formalism.ExponentWindows.E.kapExp l (ell - 1) (Formalism.ExponentWindows.E.jumpWindows ell g kind b) ≤ kapPar l g h L ∧
    Formalism.ExponentWindows.E.kapExp l (ell - 1) (Formalism.ExponentWindows.E.wideWindows ell g G S η kind b) ≤ kapPar l g h L := by
  constructor
  · obtain ⟨w₀, hw₀, hs₀⟩ := exponent_window_subset_short g h S hgh (kind t₀) (b t₀) (hb t₀)
    obtain ⟨w₁, hw₁, hs₁⟩ := exponent_window_subset_short g h S hgh (kind t₁) (b t₁) (hb t₁)
    refine le_trans (kappa_exponent_le_valuation l (ell - 1) L ?_ (by omega))
      (vPP1_le_kapPar l g h L (central_window_mem_short g h hgh) hw₀ hw₁)
    intro x hx
    obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.1 hx
    have hs' : s < ell := Finset.mem_range.1 hs
    by_cases h0 : s = t₀
    · subst h0
      rcases Finset.mem_union.1 (hs₀ hxs) with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
    by_cases h1 : s = t₁
    · subst h1
      rcases Finset.mem_union.1 (hs₁ hxs) with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
      · exact Finset.mem_union_right _ h
    · rw [ht s hs' h0 h1] at hxs
      refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
      simp only [Formalism.ExponentWindows.E.win2, Finset.mem_Icc] at hxs
      simp only [Finset.mem_Ico]
      omega
  · obtain ⟨w₀, hw₀, hs₀⟩ := exponent_window_subset_long g G S η h hG hS hη hgh (kind t₀) (b t₀) (hb t₀)
    obtain ⟨w₁, hw₁, hs₁⟩ := exponent_window_subset_long g G S η h hG hS hη hgh (kind t₁) (b t₁) (hb t₁)
    refine le_trans (kappa_exponent_le_valuation l (ell - 1) L ?_ (by omega))
      (vPP1_le_kapPar l g h L (central_window_mem_long g G η h hG hη hgh) hw₀ hw₁)
    intro x hx
    obtain ⟨s, hs, hxs⟩ := Finset.mem_biUnion.1 hx
    have hs' : s < ell := Finset.mem_range.1 hs
    by_cases h0 : s = t₀
    · subst h0
      rcases Finset.mem_union.1 (hs₀ hxs) with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ h)
    by_cases h1 : s = t₁
    · subst h1
      rcases Finset.mem_union.1 (hs₁ hxs) with h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
      · exact Finset.mem_union_right _ h
    · rw [ht s hs' h0 h1] at hxs
      refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
      have hm1 : G ≤ max G η := le_max_left _ _
      simp only [Formalism.ExponentWindows.E.win4, Finset.mem_Icc] at hxs
      simp only [Finset.mem_Ico]
      push_cast
      omega
end Formalism.MainNotions.WachCoordinates
