-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.jd_reps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:41:52.493988+00:00
-- url     : https://prove2.me/submissions/9b3470fb-0da2-418a-952d-b04838126356

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Theorems.hex_99.hex_ae.Thm_Formalism_MainNotions_G_LatticeSystems_jd_Orb_refl
import Theorems.hex_6f.hex_5d.Thm_Formalism_MainNotions_G_LatticeSystems_jd_Orb_symm
import Theorems.hex_8f.hex_7b.Thm_Formalism_MainNotions_G_LatticeSystems_jd_Orb_trans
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
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0
variable {p : ℕ}
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution (G : GAtP p) (h2 : G.FinClasses) : ∃ reps, IsReps G reps := by
  classical
  choose R hRlat hRcov using h2
  have : Nonempty G.P.Tup := ⟨fun _ => ⊥⟩

  let S : ∀ i : G.comp, G.P.Tup → Finset G.P.Tup := fun i L => (R i).filter fun L' => jd_Orb G i L L'
  let c : ∀ i : G.comp, G.P.Tup → G.P.Tup := fun i L => Classical.epsilon fun x => x ∈ S i L
  have hc : ∀ i L, L ∈ R i → c i L ∈ S i L := fun i L hL =>
    Classical.epsilon_spec (p := fun x => x ∈ S i L) ⟨L, Finset.mem_filter.2 ⟨hL, jd_Orb_refl G i L⟩⟩
  have hS : ∀ i L L', jd_Orb G i L L' → S i L = S i L' := by
    intro i L L' h
    ext x
    simp only [S, Finset.mem_filter]
    exact ⟨fun hx => ⟨hx.1, jd_Orb_trans G i (jd_Orb_symm G i h) hx.2⟩,
      fun hx => ⟨hx.1, jd_Orb_trans G i h hx.2⟩⟩
  refine ⟨Finset.univ.biUnion fun i => (R i).image fun L => (i, c i L), ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨i, -, hr⟩ := Finset.mem_biUnion.1 hr
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.1 hr
    exact hRlat i _ (Finset.mem_filter.1 (hc i L hL)).1
  · intro r hr r' hr' h11 horb
    obtain ⟨i, -, hr⟩ := Finset.mem_biUnion.1 hr
    obtain ⟨L, hL, rfl⟩ := Finset.mem_image.1 hr
    obtain ⟨i', -, hr'⟩ := Finset.mem_biUnion.1 hr'
    obtain ⟨L', hL', rfl⟩ := Finset.mem_image.1 hr'
    have hii : i = i' := h11
    subst hii
    have o1 : jd_Orb G i L (c i L) := (Finset.mem_filter.1 (hc i L hL)).2
    have o2 : jd_Orb G i L' (c i L') := (Finset.mem_filter.1 (hc i L' hL')).2
    have o3 : jd_Orb G i (c i L) (c i L') := horb
    have o4 : jd_Orb G i L L' := jd_Orb_trans G i (jd_Orb_trans G i o1 o3) (jd_Orb_symm G i o2)
    have : c i L = c i L' := by
      show Classical.epsilon (fun x => x ∈ S i L) = Classical.epsilon (fun x => x ∈ S i L')
      rw [hS i L L' o4]
    rw [this]
  · intro i L hL
    obtain ⟨L0, hL0, hγ⟩ := hRcov i L hL
    refine ⟨(i, c i L0), Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_image.2 ⟨L0, hL0, rfl⟩⟩, rfl, ?_⟩
    have o1 : jd_Orb G i L0 (c i L0) := (Finset.mem_filter.1 (hc i L0 hL0)).2
    exact jd_Orb_trans G i (jd_Orb_symm G i o1) hγ
end Formalism.MainNotions.G.LatticeSystems
