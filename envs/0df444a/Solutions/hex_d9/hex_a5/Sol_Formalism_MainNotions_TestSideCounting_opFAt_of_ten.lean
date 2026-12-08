-- Prove2me | solution 1 for Formalism.MainNotions.TestSideCounting.opFAt_of_ten
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T05:40:56.520087+00:00
-- url     : https://prove2.me/submissions/c845fe6b-ce39-4aed-821d-32d9b4dcb804

import Definitions.hex_23.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_JetMatrixAlgebra
import Definitions.hex_17.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_WspanLeOpCl
import Definitions.hex_c4.hex_d5.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_FockRAddRight
import Definitions.hex_4b.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_FirstWeightLeConductor
import Theorems.hex_5d.hex_18.Thm_Formalism_MainNotions_TestSideCounting_map_OpCl
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_02.hex_05.Thm_Formalism_GM_DimensionMonotonicity_pol_iff
import Theorems.hex_9d.hex_1b.Thm_Formalism_GM_FrozenVariableComponents_comb_castSucc
import Theorems.hex_6e.hex_62.Thm_Formalism_GM_FrozenVariableComponents_comb_last
import Theorems.hex_10.hex_3f.Thm_Formalism_GM_FrozenVariableComponents_etaPart_apply
import Theorems.hex_68.hex_34.Thm_Formalism_GM_FrozenVariableComponents_etaPart_comb
import Theorems.hex_9d.hex_6b.Thm_Formalism_GM_FrozenVariableComponents_llPart_apply
import Theorems.hex_dc.hex_c6.Thm_Formalism_GM_FrozenVariableComponents_llPart_comb
import Theorems.hex_3b.hex_cb.Thm_Formalism_GM_M_FB_evVal_castSucc
import Theorems.hex_b5.hex_f9.Thm_Formalism_GM_M_FB_evVal_last
import Theorems.hex_7a.hex_72.Thm_Formalism_GM_M_FB_ext_castSucc
import Theorems.hex_27.hex_4e.Thm_Formalism_GM_M_FB_ext_last
import Theorems.hex_12.hex_5c.Thm_Formalism_GM_M_FB_res_apply
import Theorems.hex_f0.hex_3f.Thm_Formalism_GM_M_FB_res_ext
import Theorems.hex_21.hex_b4.Thm_Formalism_GM_M_FB_snoc_deg_castSucc
import Theorems.hex_65.hex_e6.Thm_Formalism_GM_M_FB_snoc_deg_last
import Theorems.hex_47.hex_68.Thm_Formalism_GM_M_FB_snoc_vec_castSucc
import Theorems.hex_0d.hex_48.Thm_Formalism_GM_M_FB_snoc_vec_last
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_18.hex_d9.Thm_Formalism_L2_G_Model_Aa_inv_mul
import Theorems.hex_6f.hex_32.Thm_Formalism_L2_G_Model_Aa_mul_inv
import Theorems.hex_d2.hex_e2.Thm_Formalism_L2_G_Model_Lin_Pol
import Theorems.hex_4a.hex_e3.Thm_Formalism_L2_G_Model_Lin_comp
import Theorems.hex_de.hex_3e.Thm_Formalism_L2_G_Model_Lin_one
import Theorems.hex_62.hex_23.Thm_Formalism_L2_G_Model_TS_fock_pairing_bilinear
import Theorems.hex_13.hex_c5.Thm_Formalism_L2_G_Model_TS_nuOf_antitone
import Theorems.hex_40.hex_25.Thm_Formalism_L2_G_Model_mem_tens_dw
import Theorems.hex_75.hex_a1.Thm_Formalism_L2_G_Model_pol_iff
import Theorems.hex_0f.hex_db.Thm_Formalism_MainNotions_G_LatticeSystems_kp_lamAt_antitone
import Theorems.hex_86.hex_5f.Thm_Formalism_MainNotions_G_LatticeSystems_la_tw_det
import Theorems.hex_41.hex_a0.Thm_Formalism_MainNotions_Pf14_mulV_coe
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_90.hex_de.Thm_Formalism_MainNotions_TestSideCounting_Lin_OpCl
import Theorems.hex_0d.hex_f9.Thm_Formalism_MainNotions_TestSideCounting_VS_eq
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_castSucc
attribute [local simp] Formalism.GM.FrozenVariableComponents.comb_last
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.etaPart_comb
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_apply
attribute [local simp] Formalism.GM.FrozenVariableComponents.llPart_comb
attribute [local simp] Formalism.GM.M.FB.evVal_castSucc
attribute [local simp] Formalism.GM.M.FB.evVal_last
attribute [local simp] Formalism.GM.M.FB.ext_castSucc
attribute [local simp] Formalism.GM.M.FB.ext_last
attribute [local simp] Formalism.GM.M.FB.res_apply
attribute [local simp] Formalism.GM.M.FB.res_ext
attribute [local simp] Formalism.GM.M.FB.snoc_deg_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_deg_last
attribute [local simp] Formalism.GM.M.FB.snoc_vec_castSucc
attribute [local simp] Formalism.GM.M.FB.snoc_vec_last
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.Pf14.mulV_coe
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
open MvPolynomial
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14
open Formalism.L2.G.Model (Th0 Lin Aa kapR kap thF)
open Formalism.L2.G.Model.TS (fockR)
open Formalism.MainNotions.G.LatticeSystems (la_tw la_tw_det kp_lamAt_antitone)
set_option maxHeartbeats 800000
namespace Formalism.MainNotions.TestSideCounting
theorem _root_.solution (hT : TenOp) {p n' : ℕ} {W Qq O Kf : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    [Field Qq] [Algebra W Qq] [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf] [CharZero Kf]
    {ι : Qq →+* Kf} {σ : Qq ≃+* Qq} {j : W →+* O} {w : O} (hS : HidaSetting p n' W Qq O Kf ι σ j w) {m : ℕ} (hm : 1 ≤ m)
    (TT : Finset (Fin n')) (d : Fin n' → ℕ) (rest : Fin n' → Fin (m + 1) → ℤ) (hd : IsDominant rest) (c0 : ℕ)
    (h0 : ∀ t ∈ TT, nuOf (lamAt rest t) 0 ≤ c0) (h1 : ∀ t, t ∉ TT → nuOf (lamAt rest t) = 0)
    (hmat : Matrix (Fin (m + 1)) (Fin (m + 1)) Qq) (hh : IsUnit hmat.det)
    (Θ : ↥((Pol (KK O) (ι := Fin n') (m + 1) d).restrictScalars O) ≃ₗ[O] ↥(Vsp Kf (flW (m := m) d)))
    (hΘ : IsTrueTheta hS d (flW d) (vecE n') hmat Θ) : OpFAt TT d rest c0 Θ := by
  intro κ β s F
  have hanti := kp_lamAt_antitone rest hd
  have hV : Vsp Kf rest = tensorLat Kf Kf (fun t => dualWeyl Kf (m + 1) (m + 1) (nuOf (lamAt rest t))) := by
    unfold Vsp
    congr 1
    funext t
    rw [if_pos (hanti t)]
  obtain ⟨L, a, hL, hmain⟩ := hT Kf n' m hm (vecE n') TT d c0 (fun t => nuOf (lamAt rest t))
    (fun t => Formalism.L2.G.Model.TS.nuOf_antitone (hanti t)) h0 h1 β (hV ▸ β.2) s (hV ▸ s.2)
  set A : Fin n' → Matrix (Fin (m + 1)) (Fin (m + 1)) Kf := fun x => Aa (vecE n' x) (la_tw ι σ x.val hmat)⁻¹ with hA
  set A' : Fin n' → Matrix (Fin (m + 1)) (Fin (m + 1)) Kf := fun x => Aa (vecE n' x) (la_tw ι σ x.val hmat) with hA'
  have hAA' : ∀ x, A x * A' x = 1 := fun x => Formalism.L2.G.Model.Aa_inv_mul _ _ (la_tw_det _ _ _ _ hh)
  have hA'A : ∀ x, A' x * A x = 1 := fun x => Formalism.L2.G.Model.Aa_mul_inv _ _ (la_tw_det _ _ _ _ hh)
  set G0 := map (kapR hS) (F : MvPolynomial (Fin n' × Fin (m + 1)) (KK O)) with hG0
  have hG0P : G0 ∈ Pol Kf (ι := Fin n') (m + 1) d := (Formalism.L2.G.Model.pol_iff hS _ _ _).1 F.2
  set G := Lin A G0 with hG
  have hGP : G ∈ Pol Kf (ι := Fin n') (m + 1) d := Formalism.L2.G.Model.Lin_Pol _ _ hG0P
  obtain ⟨hEP, hpair⟩ := hmain G hGP
  set E0 := ∑ l ∈ L, a l • opWord l G with hE0
  let kS : Kf →+* KK O := ((kap hS).symm : Kf ≃ₐ[O] KK O)
  have hkk : ∀ x : Kf, kapR hS (kS x) = x := fun x => (kap hS).apply_symm_apply x
  have hkk' : ∀ x : KK O, kS (kapR hS x) = x := fun x => (kap hS).symm_apply_apply x
  have hmm : ∀ P : MvPolynomial (Fin n' × Fin (m + 1)) Kf, map (kapR hS) (map kS P) = P := by
    intro P
    rw [map_map]
    have : (kapR hS).comp kS = RingHom.id Kf := RingHom.ext hkk
    rw [this, map_id]
  have hmm' : map kS G0 = (F : MvPolynomial (Fin n' × Fin (m + 1)) (KK O)) := by
    rw [hG0, map_map]
    have : kS.comp (kapR hS) = RingHom.id (KK O) := RingHom.ext hkk'
    rw [this, map_id]
  let Fp : MvPolynomial (Fin n' × Fin (m + 1)) (KK O) := map kS (Lin A' (κ • E0))
  have hFpP : Fp ∈ Pol (KK O) (ι := Fin n') (m + 1) d := by
    rw [Formalism.L2.G.Model.pol_iff hS, hmm]
    exact Formalism.L2.G.Model.Lin_Pol _ _ (Submodule.smul_mem _ _ hEP)
  have hE0cl : κ • E0 ∈ OpCl TT c0 (Submodule.span Kf {G}) := by
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun l hl => Submodule.smul_mem _ _ ?_)
    exact Submodule.subset_span ⟨G, Submodule.mem_span_singleton_self _, l, (hL l hl).1, (hL l hl).2, rfl⟩
  have hback : Lin A' G = G0 := by
    rw [hG, Formalism.L2.G.Model.Lin_comp]
    simp only [hAA']
    exact Formalism.L2.G.Model.Lin_one _
  have hcl2 : Lin A' (κ • E0) ∈ OpCl TT c0 (Submodule.span Kf {G0}) := by
    refine Lin_OpCl A' A hA'A TT c0 _ _ ?_ _ hE0cl
    intro f hf
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hf
    rw [map_smul, hback]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  refine ⟨⟨Fp, hFpP⟩, ?_, ?_⟩
  · have := map_OpCl kS TT c0 G0 _ hcl2
    rw [hmm'] at this
    exact this
  · intro Y
    have hY : (Y : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf) ∈ Formalism.L2.G.Model.VS Kf m (vecE n') d := by
      rw [VS_eq]; exact Y.2
    obtain ⟨H, hH, hYH⟩ := (Formalism.L2.G.Model.mem_tens_dw Kf m hm (vecE n') d _).1 hY
    have e1 : ((Θ ⟨Fp, hFpP⟩ : Vsp Kf (flW (m := m) d)) : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf) =
        κ • Th0 Kf m (vecE n') E0 := by
      rw [hΘ ⟨Fp, hFpP⟩]
      show Th0 Kf m (vecE n') (Lin A (map (kapR hS) Fp)) = _
      rw [hmm, Formalism.L2.G.Model.Lin_comp]
      simp only [hA'A]
      rw [Formalism.L2.G.Model.Lin_one, map_smul]
    have e2 : ((Θ F : Vsp Kf (flW (m := m) d)) : MvPolynomial (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf) =
        Th0 Kf m (vecE n') G := hΘ F
    rw [e1, e2, hYH, (Formalism.L2.G.Model.TS.fock_pairing_bilinear (Fin n' × (Fin (m + 1) × Fin (m + 1))) Kf
      (Th0 Kf m (vecE n') E0) 0 (Th0 Kf m (vecE n') H) κ).2.1, hpair H hH]
end Formalism.MainNotions.TestSideCounting
