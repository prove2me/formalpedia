-- Prove2me | solution 1 for GlobalTheory.SignedHC.goodPar_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T14:33:34.845793+00:00
-- url     : https://prove2.me/submissions/33fcf7fd-fd4c-4d66-8722-afca59f0a0b7

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
import Theorems.hex_d2.hex_5e.Thm_GlobalTheory_SignedHC_IsRegular_eq_ofSign
import Theorems.hex_74.hex_60.Thm_GlobalTheory_SignedHC_strictAnti_descEnum
import Theorems.hex_1e.hex_3c.Thm_GlobalTheory_SignedHC_descEnum_mem
import Theorems.hex_97.hex_db.Thm_GlobalTheory_SignedHC_image_descEnum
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
open GlobalTheory GlobalTheory.SignedHC
namespace GlobalTheory.SignedHC
theorem _root_.solution {n p q : ℕ} {S : SPar} : GoodPar n p q S ↔ IsHC n S ∧ signature S = (p, q) := by
  have key : ∀ (f : Fin n → ℚ) (ε : Fin n → Bool), Function.Injective f → ∀ s : Bool,
      ((univ.image fun a => (f a, ε a)).filter fun x => x.2 = s).card = (univ.filter fun a => ε a = s).card := by
    intro f ε hf s
    rw [filter_image, card_image_of_injective _ fun a b h => hf (congrArg Prod.fst h)]
  constructor
  · rintro ⟨lam, ε, ⟨hanti, f, hf, rfl⟩, hHC, hp, hq⟩
    have hinj : Function.Injective f := fun a b h => hanti.injective (by rw [hf, hf, h])
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro x hx y hy e
      obtain ⟨a, -, rfl⟩ := mem_image.1 hx
      obtain ⟨b, -, rfl⟩ := mem_image.1 hy
      rw [hinj e]
    · rw [card_image_of_injective _ fun a b h => hinj (congrArg Prod.fst h)]; simp
    · intro x hx
      obtain ⟨s, hs⟩ := mem_entries.1 hx
      obtain ⟨a, -, e⟩ := mem_image.1 hs
      obtain ⟨z, hz⟩ := hHC.2 a
      refine ⟨z, ?_⟩
      have e1 : f a = x := congrArg Prod.fst e
      rw [hf, e1] at hz
      have : ((x : ℚ) : ℝ) = ((((n : ℚ) - 1) / 2 + z : ℚ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    · simp only [signature, nPlus, nMinus, key f ε hinj, hp, hq]
  · rintro ⟨⟨hreg, hcard, hco⟩, hsig⟩
    have hc : (entries S).card = n := hreg.card_entries.trans hcard
    have hS : S = univ.image fun a => (descEnum _ hc a, sign S (descEnum _ hc a)) := by
      conv_lhs => rw [hreg.eq_ofSign, ← image_descEnum _ hc, ofSign, image_image]
      rfl
    have hanti : StrictAnti fun a => ((descEnum _ hc a : ℚ) : ℝ) :=
      fun a b h => by simpa using strictAnti_descEnum _ hc h
    refine ⟨fun a => (descEnum _ hc a : ℝ), fun a => sign S (descEnum _ hc a), ⟨hanti, _, fun _ => rfl, hS⟩,
      ⟨hanti, fun a => ?_⟩, ?_, ?_⟩
    · obtain ⟨z, hz⟩ := hco _ (descEnum_mem _ hc a)
      exact ⟨z, by simp only [hz]; push_cast; ring⟩
    · rw [← key _ _ (strictAnti_descEnum _ hc).injective, ← hS]; exact congrArg Prod.fst hsig
    · rw [← key _ _ (strictAnti_descEnum _ hc).injective, ← hS]; exact congrArg Prod.snd hsig
end GlobalTheory.SignedHC
