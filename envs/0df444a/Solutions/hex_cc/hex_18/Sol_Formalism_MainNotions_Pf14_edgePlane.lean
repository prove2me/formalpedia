-- Prove2me | solution 1 for Formalism.MainNotions.Pf14.edgePlane
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:23:38.047211+00:00
-- url     : https://prove2.me/submissions/d19f76dc-688b-41dc-ab27-43a97cfa1484

import Definitions.hex_b5.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_ManyEdges
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Definitions.hex_80.hex_1b.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_EdgePlane
import Theorems.hex_50.hex_65.Thm_Formalism_MainNotions_Pf14_isEdge_of_basis
import Theorems.hex_5a.hex_39.Thm_Formalism_MainNotions_Pf14_matQ_inv
import Theorems.hex_5a.hex_ef.Thm_Formalism_MainNotions_Pf14_src_eq
import Theorems.hex_0e.hex_60.Thm_Formalism_MainNotions_Pf14_tgt_le_of_plane
import Theorems.hex_c1.hex_a3.Thm_Formalism_MainNotions_Pf14_plane_le_of_tgt
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_54.hex_6c.Thm_Formalism_MainNotions_G_LatticeSystems_la_factor
import Theorems.hex_f5.hex_0c.Thm_Formalism_MainNotions_G_LatticeSystems_lc_main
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
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G
namespace Formalism.MainNotions.Pf14
theorem _root_.solution : EdgePlane := by
  intro p n' _ W Qq O Kf _ _ _ _ _ _ _ _ _ _ ι σ j w hS φ _ m r h hh
  have := hS.frac_alt
  have hp0 : (p : W) ≠ 0 := hS.p_unif.ne_zero
  have hpQ : (p : Qq) ≠ 0 := by
    rw [← map_natCast (algebraMap W Qq)]
    exact fun h => hp0 ((IsFractionRing.injective W Qq) (by rw [h, map_zero]))
  refine ⟨?_, ?_, ?_⟩
  · intro e he hsrc
    obtain ⟨ge, hge⟩ := LatticeSystems.lc_main p n' r (m + 1) hS.p_unif hS.res_card (by have := hS.five_le; omega)
      (by have := hS.two_le; omega) e he
    obtain ⟨hdet, hs, ht⟩ := hge
    obtain ⟨U, hU⟩ := LatticeSystems.la_factor (O := W) h ge (by rw [← hs, hsrc])
    obtain ⟨U', hU'⟩ := LatticeSystems.la_factor (O := W) ge h (by rw [← hs, hsrc])
    have hUU : U * U' = 1 := by
      have h1 : h * (U * U').map (algebraMap W Qq) = h * 1 := by
        rw [Matrix.map_mul, ← Matrix.mul_assoc, ← hU, ← hU', Matrix.mul_one]
      have h2 : (U * U').map (algebraMap W Qq) = 1 := by
        have h3 := congrArg (fun X => h⁻¹ * X) h1
        simpa only [← Matrix.mul_assoc, Matrix.nonsing_inv_mul h hh, Matrix.one_mul] using h3
      ext a b
      apply IsFractionRing.injective W Qq
      have h4 := congrFun (congrFun h2 a) b
      rw [Matrix.map_apply] at h4
      rw [h4, Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp
    obtain ⟨g, hg⟩ : ∃ g : Matrix (Fin (m + 1)) (Fin (m + 1)) (WF p n'), g = fun a b => φ.symm (U' b a) := ⟨_, rfl⟩
    obtain ⟨gi, hgi⟩ : ∃ gi : Matrix (Fin (m + 1)) (Fin (m + 1)) (WF p n'), gi = fun a b => φ.symm (U b a) :=
      ⟨_, rfl⟩
    have hggi : g * gi = 1 := by
      refine Matrix.ext fun a b => ?_
      apply φ.injective
      rw [Matrix.mul_apply, map_sum, hg, hgi]
      simp only [map_mul, RingEquiv.apply_symm_apply]
      have h1 := congrFun (congrFun hUU b) a
      rw [Matrix.mul_apply] at h1
      calc ∑ x, U' x a * U b x = ∑ x, U b x * U' x a := Finset.sum_congr rfl fun x _ => mul_comm _ _
        _ = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) W) b a := h1
        _ = φ ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) (WF p n')) a b) := by
            rw [Matrix.one_apply, Matrix.one_apply]
            by_cases hab : a = b
            · rw [if_pos hab, if_pos hab.symm, map_one]
            · rw [if_neg hab, if_neg (Ne.symm hab), map_zero]
    have hgl : IsGLW g := by
      unfold IsGLW
      have h1 : g.det * gi.det = 1 := by rw [← Matrix.det_mul, hggi, Matrix.det_one]
      exact IsUnit.of_mul_eq_one _ h1
    have hinv : g⁻¹ = gi := Matrix.inv_eq_right_inv hggi
    have hN : (Ng φ g).map (algebraMap W Qq) = U.map (algebraMap W Qq) := by
      ext a b
      simp only [Matrix.map_apply, Ng, hinv, hgi, RingEquiv.apply_symm_apply]
    refine ⟨g, hgl, ?_⟩
    rw [matQ_inv φ g hgl, hN, ← hU]
    exact ⟨hdet, hs, ht⟩
  · intro g e hg hr he
    refine ⟨isEdge_of_basis p n' r hp0 hS.res_card hr e _ he, ?_⟩
    rw [he.2.1]
    exact src_eq φ g hg h
  · intro g g' e e' hg hg' he he'
    obtain ⟨-, hs, ht⟩ := he
    obtain ⟨-, hs', ht'⟩ := he'
    rw [src_eq φ g hg h] at hs
    rw [src_eq φ g' hg' h] at hs'
    rw [matQ_inv φ g hg] at ht
    rw [matQ_inv φ g' hg'] at ht'
    change e.tgt = colSpan W (h * (Ng φ g).map (algebraMap W Qq) * dD Qq p r (m + 1)) at ht
    change e'.tgt = colSpan W (h * (Ng φ g').map (algebraMap W Qq) * dD Qq p r (m + 1)) at ht'
    constructor
    · intro hee
      subst hee
      apply le_antisymm
      · exact plane_le_of_tgt φ r hpQ g g' h hh (by rw [← ht, ← ht'])
      · exact plane_le_of_tgt φ r hpQ g' g h hh (by rw [← ht, ← ht'])
    · intro hpl
      obtain ⟨s, t⟩ := e
      obtain ⟨s', t'⟩ := e'
      simp only at hs hs' ht ht'
      rw [Edge.mk.injEq]
      refine ⟨by rw [hs, hs'], ?_⟩
      rw [ht, ht']
      apply le_antisymm
      · exact tgt_le_of_plane φ r hpQ g g' hg hg' h hpl.le
      · exact tgt_le_of_plane φ r hpQ g' g hg' hg h hpl.ge
end Formalism.MainNotions.Pf14
