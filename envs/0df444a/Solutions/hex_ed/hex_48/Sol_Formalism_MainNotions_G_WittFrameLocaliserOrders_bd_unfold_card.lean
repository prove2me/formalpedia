-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.bd_unfold_card
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T07:50:56.632096+00:00
-- url     : https://prove2.me/submissions/908363a4-8c7d-4ca8-86d7-bc4709a41c08

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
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



set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution {n' : ℕ} [NeZero n'] (TT : Finset (Fin n')) (y : ℤ) (L : ℕ) (hL : L ≤ n') :
    ((Finset.Ico y (y + L)).filter fun t => posOf n' t ∈ TT).card ≤
      (TT.map Fin.valEmbedding ∩ Formalism.G0.window n' (y % (n' : ℤ)).toNat L).card := by
  have hn : (0 : ℤ) < n' := by exact_mod_cast NeZero.pos n'
  apply Finset.card_le_card_of_injOn (fun t => (posOf n' t).val)
  · intro t ht
    simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at ht
    obtain ⟨⟨h1, h2⟩, h3⟩ := ht
    simp only [Finset.coe_inter, Set.mem_inter_iff, Finset.mem_coe]
    refine ⟨Finset.mem_map.mpr ⟨_, h3, rfl⟩, ?_⟩
    unfold Formalism.G0.window
    refine Finset.mem_image.mpr ⟨(t - y).toNat, Finset.mem_range.mpr (by omega), ?_⟩
    unfold posOf
    simp only
    have e1 : (((y % (n' : ℤ)).toNat + (t - y).toNat : ℕ) : ℤ) = y % n' + (t - y) := by
      have := Int.emod_nonneg y hn.ne'
      push_cast
      rw [Int.toNat_of_nonneg this, Int.toNat_of_nonneg (by omega)]
    have e2 : ((((y % (n' : ℤ)).toNat + (t - y).toNat) % n' : ℕ) : ℤ) = t % n' := by
      push_cast [e1] at e1 ⊢
      rw [e1]
      have : y % (n' : ℤ) + (t - y) = t - (n' : ℤ) * (y / n') := by
        have := Int.emod_add_mul_ediv y n'
        linarith
      rw [this, Int.sub_mul_emod_self_left]
    have e3 : (((t % (n' : ℤ)).toNat % n' : ℕ) : ℤ) = t % n' := by
      have h0 := Int.emod_nonneg t hn.ne'
      have h1 := Int.emod_lt_of_pos t hn
      push_cast
      rw [Int.toNat_of_nonneg h0, Int.emod_emod_of_dvd _ (dvd_refl _)]
    exact_mod_cast e2.trans e3.symm
  · intro a ha b hb hab
    simp only [Finset.coe_filter, Finset.mem_Ico, Set.mem_ofPred_eq] at ha hb
    unfold posOf at hab
    simp only at hab
    have ea : (((a % (n' : ℤ)).toNat % n' : ℕ) : ℤ) = a % n' := by
      have h0 := Int.emod_nonneg a hn.ne'
      push_cast
      rw [Int.toNat_of_nonneg h0, Int.emod_emod_of_dvd _ (dvd_refl _)]
    have eb : (((b % (n' : ℤ)).toNat % n' : ℕ) : ℤ) = b % n' := by
      have h0 := Int.emod_nonneg b hn.ne'
      push_cast
      rw [Int.toNat_of_nonneg h0, Int.emod_emod_of_dvd _ (dvd_refl _)]
    have hm : a % (n' : ℤ) = b % n' := by rw [← ea, ← eb, hab]
    have hd : (n' : ℤ) ∣ a - b := Int.ModEq.dvd (show b ≡ a [ZMOD (n' : ℤ)] from hm.symm)
    obtain ⟨c, hc⟩ := hd
    have hLz : (L : ℤ) ≤ n' := by exact_mod_cast hL
    have : c = 0 := by
      by_contra hc0
      rcases lt_or_gt_of_ne hc0 with h | h
      · have : (n' : ℤ) * c ≤ -(n' : ℤ) := by nlinarith
        omega
      · have : (n' : ℤ) ≤ (n' : ℤ) * c := by nlinarith
        omega
    subst this
    omega
end Formalism.MainNotions.G.WittFrameLocaliserOrders
