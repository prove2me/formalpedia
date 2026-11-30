-- Prove2me | solution 1 for Formalism.MainNotions.PlaneGram.Br.plane_gram_of_theorem_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:31:22.647293+00:00
-- url     : https://prove2.me/submissions/e0e2c64f-9a13-4a62-a48e-73d4332dfeef

import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
import Definitions.hex_a3.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_AddMemSupportOfMemSupportCoefOut
import Definitions.hex_80.hex_c2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_Monomial
import Definitions.hex_02.hex_7d.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrData
import Theorems.hex_81.hex_cd.Thm_Formalism_MainNotions_PlaneGram_Br_vBB_rename
import Theorems.hex_fa.hex_a1.Thm_Formalism_MainNotions_PlaneGram_Br_valS_transport
import Theorems.hex_95.hex_05.Thm_Formalism_MainNotions_PlaneGram_Br_fM_injective
import Theorems.hex_28.hex_72.Thm_Formalism_MainNotions_PlaneGram_Br_sg_M
import Theorems.hex_da.hex_b4.Thm_Formalism_MainNotions_PlaneGram_Br_mem_chain
import Theorems.hex_53.hex_d1.Thm_Formalism_MainNotions_PlaneGram_Br_mem_link
import Theorems.hex_f7.hex_88.Thm_Formalism_MainNotions_PlaneGram_Br_gO_inj
import Theorems.hex_58.hex_e5.Thm_Formalism_MainNotions_PlaneGram_Br_fM_inj
import Theorems.hex_22.hex_19.Thm_Formalism_MainNotions_PlaneGram_Br_ph_comm
import Theorems.hex_5f.hex_b1.Thm_Formalism_MainNotions_PlaneGram_Br_fock_rename_gaAct_rename_eq_Bform
import Theorems.hex_e1.hex_c9.Thm_Formalism_MainNotions_PlaneGram_Br_Dm_eq
import Theorems.hex_3a.hex_98.Thm_Formalism_MainNotions_PlaneGram_Br_Dl_eq
import Theorems.hex_d2.hex_e0.Thm_Formalism_MainNotions_PlaneGram_Br_kapD_eq
import Theorems.hex_86.hex_f1.Thm_Formalism_MainNotions_PlaneGram_Br_normShift_eq
import Theorems.hex_b0.hex_e2.Thm_Formalism_MainNotions_PlaneGram_Br_valid_toData
import Theorems.hex_6f.hex_e7.Thm_Formalism_MainNotions_PlaneGram_Br_natCeil_le_two_mul_of_one_le
import Theorems.hex_f4.hex_e1.Thm_Formalism_MainNotions_PlaneGram_Br_hypH_toData
import Theorems.hex_63.hex_0b.Thm_Formalism_MainNotions_PlaneGram_Br_hc_toData
import Theorems.hex_ec.hex_65.Thm_Formalism_MainNotions_PlaneGram_Br_inXX_toData
import Theorems.hex_1c.hex_2d.Thm_Formalism_MainNotions_PlaneGram_Br_exists_pre
import Theorems.hex_5b.hex_10.Thm_Formalism_MainNotions_PlaneGram_Br_phDeg_mem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c0.hex_47.Thm_Formalism_MainNotions_G_GLWeightTheory_homRepresentation_apply
import Theorems.hex_8a.hex_2d.Thm_Formalism_MainNotions_G_GLWeightTheory_prodRepresentation_apply
import Theorems.hex_43.hex_ca.Thm_Formalism_MainNotions_G_GLWeightTheory_restrictRepresentation_coe
import Theorems.hex_42.hex_88.Thm_Formalism_MainNotions_G_GLWeightTheory_restricted_operator_coe
import Theorems.hex_49.hex_87.Thm_Formalism_MainNotions_PlaneGram_dvrHyp
import Theorems.hex_b1.hex_82.Thm_Formalism_MainNotions_PlaneGram_geQ_iff
import Theorems.hex_79.hex_f3.Thm_Formalism_MainNotions_PlaneGram_geQ_nat_iff
import Theorems.hex_60.hex_08.Thm_Formalism_MainNotions_PlaneGram_geQ_vBB_iff
import Theorems.hex_1d.hex_41.Thm_Formalism_MainNotions_PlaneGram_geZ_iff
import Theorems.hex_6a.hex_c1.Thm_Formalism_MainNotions_PlaneGram_leQ_iff
import Theorems.hex_6d.hex_a6.Thm_Formalism_MainNotions_PlaneGram_vBB_zero_iff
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
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.homRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.prodRepresentation_apply
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restrictRepresentation_coe
attribute [local simp] Formalism.MainNotions.G.GLWeightTheory.restricted_operator_coe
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
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
open Formalism.MainNotions.PlaneGram.Br
namespace Formalism.MainNotions.PlaneGram.Br
theorem _root_.solution {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    (S : G.UniformizedDVR p O) {n' : ℕ} (hG : G.AdmissibleDVR p n' O) (hT : LiftBoundUniform (G.KK O) (vQ p S) p 1)
    {CH : ℝ} (hCH : 26 ≤ CH) : PlaneGramData.ProjectionDerivativeEstimate p O CH 2 24 60 := by
  intro r _ J _ Dt hH hc F hXX hF0
  have hp := hG.prime
  have h0 : vBB (vQ p S) (rename (Prod.map (gO Dt) id) F) = 0 := by
    rw [vBB_rename _ (gO_inj Dt)]; exact (vBB_zero_iff hp S F).mp hF0
  obtain ⟨G', R', ⟨⟨hGi, hGv⟩, hGc, hGl⟩, -, hRv, -, hRc, hGd, hRd, hBB, hB⟩ :=
    hT (dvrHyp S hG) (toData Dt) (valid_toData Dt S) (hypH_toData Dt hCH hH) (hc_toData Dt hc) _
      (inXX_toData Dt F hXX) h0
  obtain ⟨G0, rfl⟩ := exists_pre Dt G' hGv
  obtain ⟨R0, rfl⟩ := exists_pre Dt R' hRv
  have h2c := natCeil_le_two_mul_of_one_le Dt.c Dt.one_le_c
  have hcc : Dt.c ≤ ((⌈Dt.c⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
  have hE : (toData Dt).E p 1 2 = Dt.EE 2 := by
    unfold TwistData.E PlaneGramData.SignedChainData.EE
    rw [Dm_eq, Dl_eq, kapD_eq]
  rw [← map_add, ph_comm] at hBB hB
  refine ⟨G0, R0, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro mo
    rw [geQ_iff S]
    have := hGi (mo.mapDomain (Prod.map (fM Dt) id))
    rw [coeff_rename_mapDomain _ (fM_inj Dt)] at this
    have h3 := (geQ_nat_iff S (G0.coeff mo) 0).mpr (by simpa using this)
    rw [geQ_iff S] at h3
    simpa using h3
  · intro j i
    obtain ⟨j, rfl⟩ := (zE J).surjective j
    have := hGc j i
    rw [valS_transport (fM Dt) (fM_injective Dt) _ _ Dt.modelLet (Dt.chainML (zE J j) i) (sg_M Dt)
      (mem_chain Dt j i), ← geZ_iff] at this
    intro k hk
    refine le_trans ?_ (this k hk)
    show Dt.th (zE J j) i - Dt.sl (zE J j) i - 24 * Dt.c ≤
      Dt.th (zE J j) i - Dt.sl (zE J j) i - 12 * ((⌈Dt.c⌉₊ : ℕ) : ℝ)
    linarith
  · intro j m hm
    obtain ⟨j, rfl⟩ := (zE J).surjective j
    have := hGl j m hm
    rw [valS_transport (fM Dt) (fM_injective Dt) _ _ Dt.modelLet (Dt.linkML (zE J j) m) (sg_M Dt)
      (mem_link Dt j m), ← geZ_iff] at this
    intro k hk
    refine le_trans ?_ (this k hk)
    show Dt.thL (zE J j) m - 60 * Dt.c ≤ Dt.thL (zE J j) m - 30 * ((⌈Dt.c⌉₊ : ℕ) : ℝ)
    linarith
  · intro mo
    rw [geQ_iff S]
    have := hRc (mo.mapDomain (Prod.map (fM Dt) id))
    rw [coeff_rename_mapDomain _ (fM_inj Dt), hE] at this
    refine le_trans (WithTop.coe_le_coe.mpr ?_) this
    show Dt.c - Dt.EE 2 ≤ ((⌈Dt.c⌉₊ : ℕ) : ℝ) - Dt.EE 2
    linarith
  · intro mo hmo
    simp only [Finset.mem_union] at hmo
    rcases hmo with h | h
    · exact phDeg_mem Dt G0 hGd mo h
    · exact phDeg_mem Dt R0 hRd mo h
  · rw [geQ_vBB_iff hp S]
    rw [vBB_rename _ (gO_inj Dt), normShift_eq Dt hp S, kapD_eq] at hBB
    exact hBB
  · rw [leQ_iff S]
    rw [fock_rename_gaAct_rename_eq_Bform, normShift_eq Dt hp S, kapD_eq, hE] at hB
    by_cases htop : vR (vQ p S) (Dt.Bform F (Dt.ph (G0 + R0))) = ⊤
    · rw [htop, top_add] at hB
      exact absurd hB (WithTop.not_top_le_coe _)
    · obtain ⟨x, hx⟩ := WithTop.ne_top_iff_exists.mp htop
      rw [← hx] at hB ⊢
      rw [← WithTop.coe_add, WithTop.coe_le_coe] at hB
      rw [WithTop.coe_le_coe]
      linarith
end Formalism.MainNotions.PlaneGram.Br
