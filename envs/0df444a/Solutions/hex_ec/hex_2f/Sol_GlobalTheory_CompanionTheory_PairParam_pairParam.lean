-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PairParam.pairParam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T02:24:19.973869+00:00
-- url     : https://prove2.me/submissions/b5e0f86b-756c-4486-94fc-d8e16d365855

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_7d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_CharpolyBlockAndInvariantUnderStabilizerNilradic
import Definitions.hex_fc.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwCentPreservesFlag
import Definitions.hex_ef.hex_e9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AevalIntertwining
import Definitions.hex_e2.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ImgEqOfInvariant
import Theorems.hex_78.hex_e2.Thm_GlobalTheory_CompanionTheory_PairParam_exists_signs
import Theorems.hex_55.hex_01.Thm_GlobalTheory_CompanionTheory_PairParam_exists_invol
import Theorems.hex_de.hex_c8.Thm_GlobalTheory_CompanionTheory_PairParam_exists_atoms
import Theorems.hex_0e.hex_83.Thm_GlobalTheory_CompanionTheory_PairParam_perpD_anti
import Theorems.hex_c8.hex_6e.Thm_GlobalTheory_CompanionTheory_PairParam_img_eq_of_invariant
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_67.hex_b9.Thm_GlobalTheory_CompanionTheory_FlagCent_perpD_perpD
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv



set_option autoImplicit false
open Polynomial Matrix PositivityTheory.Rg.BcB
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PairParam
open PositivityTheory.Rg.BcB.D4
namespace GlobalTheory.CompanionTheory.PairParam
theorem _root_.solution : PairParam := by
  intro E _ _ _ n d hd
  let f : Module.End E (Fin n → E) := Matrix.toLin' (nrm d).val
  have hcp : LinearMap.charpoly f = (nrm d).val.charpoly := by
    simp [f, Matrix.charpoly_toLin']
  have hs : Squarefree (LinearMap.charpoly f) := by
    rw [hcp]
    exact Polynomial.Separable.squarefree hd
  obtain ⟨A, hA, L, hind, hne, hinv, hall⟩ := exists_atoms f hs
  let S : Set A → Submodule E (Fin n → E) := fun I => ⨆ i ∈ I, L i
  have hSinv : ∀ I, ∀ x ∈ S I, f x ∈ S I := by
    intro I x hx
    have h1 : S I ≤ (S I).comap f := by
      refine iSup₂_le fun i hi x hx => ?_
      exact (le_iSup₂_of_le (f := fun i (_ : i ∈ I) => L i) i hi le_rfl : L i ≤ S I) (hinv i x hx)
    exact h1 hx
  have hSle : ∀ I J, S I ≤ S J ↔ I ⊆ J := by
    intro I J
    constructor
    · intro h a ha
      by_contra hc
      have h1 : L a ≤ S I := le_iSup₂_of_le (f := fun i (_ : i ∈ I) => L i) a ha le_rfl
      have h2 : S J ≤ ⨆ j, ⨆ (_ : j ≠ a), L j :=
        iSup₂_le fun j hj => le_iSup₂_of_le (f := fun j (_ : j ≠ a) => L j) j (fun e => hc (e ▸ hj)) le_rfl
      exact hne a ((hind a).eq_bot_of_le (h1.trans (h.trans h2)))
    · intro h
      exact biSup_mono h
  have hSinj : ∀ I J, S I = S J → I = J := fun I J h =>
    Set.Subset.antisymm ((hSle _ _).1 h.le) ((hSle _ _).1 h.ge)
  have hstab : ∀ I, img (nrm d) (S I) = S I := fun I => img_eq_of_invariant _ _ (hSinv I)
  have hexists : ∀ W, img (nrm d) W = W → ∃ I, W = S I := by
    intro W hW
    refine hall W fun x hx => ?_
    rw [← hW]
    exact ⟨x, hx, rfl⟩
  have hφφ : ∀ W, perpD (conjE E) d (perpD (conjE E) d W) = img (nrm d) W := fun W =>
    GlobalTheory.CompanionTheory.FlagCent.perpD_perpD (conjE E) (fun a => NumberField.IsCMField.complexConj_apply_apply E a) d W
  have hφstab : ∀ W, img (nrm d) W = W → img (nrm d) (perpD (conjE E) d W) = perpD (conjE E) d W := by
    intro W hW
    rw [← hφφ, hφφ W, hW]
  have hcex : ∀ I, ∃ J, perpD (conjE E) d (S I) = S J := fun I => hexists _ (hφstab _ (hstab I))
  choose c hc using hcex
  have hanti : Antitone c := by
    intro I J h
    refine (hSle _ _).1 ?_
    rw [← hc, ← hc]
    exact perpD_anti _ _ ((hSle _ _).2 h)
  have hcc : ∀ I, c (c I) = I := fun I => hSinj _ _ (by rw [← hc, ← hc, hφφ, hstab])
  obtain ⟨ι, hι, hcι⟩ := exists_invol c hanti hcc
  obtain ⟨m, T, hT1, hT2, hT3, hT4, hT5⟩ := exists_signs ι hι
  have hSinf : ∀ I J, S (I ∩ J) = S I ⊓ S J := by
    intro I J
    obtain ⟨Q, hQ⟩ := hall (S I ⊓ S J) fun x hx => ⟨hSinv I x hx.1, hSinv J x hx.2⟩
    have h1 : Q ⊆ I := (hSle _ _).1 (hQ.symm.le.trans inf_le_left)
    have h2 : Q ⊆ J := (hSle _ _).1 (hQ.symm.le.trans inf_le_right)
    have h3 : I ∩ J ⊆ Q := (hSle _ _).1 (by
      have : S (I ∩ J) ≤ S I ⊓ S J :=
        le_inf ((hSle _ _).2 Set.inter_subset_left) ((hSle _ _).2 Set.inter_subset_right)
      exact this.trans hQ.le)
    have h4 : I ∩ J = Q := Set.Subset.antisymm h3 (Set.subset_inter h1 h2)
    rw [h4]
    exact hQ.symm
  refine ⟨m, fun e => S (T e), fun e => ⟨hstab _, ?_⟩, fun W hW => ?_, ?_, fun e e' => ?_, fun e e' h => ?_,
    fun e => ?_⟩
  · rw [hc, hSle, hcι]
    rintro a ha ⟨b, hb, rfl⟩
    exact hT1 _ _ hb ha
  · obtain ⟨I, rfl⟩ := hexists W hW.1
    have h2 := hW.2
    rw [hc, hSle, hcι] at h2
    have h3 : ∀ a ∈ I, ι a ∉ I := fun a ha hb => h2 ha ⟨ι a, hb, hι a⟩
    obtain ⟨e, he, hu⟩ := hT2 I h3
    exact ⟨e, congrArg S he, fun e' h => hu e' (hSinj _ _ h)⟩
  · show S (T 0) = ⊥
    rw [hT3]
    simp [S]
  · show S (T (sMeet e e')) = S (T e) ⊓ S (T e')
    rw [hT4, hSinf]
  · exact (hSle _ _).2 (hT5 e e' h)
  · show perpD (conjE E) d (perpD (conjE E) d (S (T e))) = S (T e)
    rw [hφφ, hstab]
end GlobalTheory.CompanionTheory.PairParam
