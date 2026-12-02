-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.xUnit_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:06:28.494702+00:00
-- url     : https://prove2.me/submissions/8c1c4038-6252-4842-9b34-26de414363e6

import Definitions.hex_0a.hex_42.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_NumericalIdentityScalar
import Definitions.hex_36.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_EvalIdFrameRowAct
import Definitions.hex_9c.hex_24.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_SumIccEqRange
import Theorems.hex_7a.hex_dc.Thm_Formalism_L2_PairingIndexBounds_Ent_FrameUnitLemmas_Sim_mem
import Theorems.hex_ab.hex_96.Thm_Formalism_L2_PairingIndexBounds_Ent_FrameUnitLemmas_Sim_congr
import Theorems.hex_04.hex_cf.Thm_Formalism_L2_PairingIndexBounds_Ent_FrameUnitLemmas_Sim_mul
import Theorems.hex_9c.hex_5f.Thm_Formalism_L2_PairingIndexBounds_Ent_FrameUnitLemmas_Sim_inv
import Theorems.hex_68.hex_68.Thm_Formalism_L2_PairingIndexBounds_Ent_FrameUnitLemmas_Sim_pow
import Theorems.hex_cf.hex_be.Thm_Formalism_L2_PairingIndexBounds_Ent_FrameUnitLemmas_Sim_zpow
import Theorems.hex_17.hex_57.Thm_Formalism_L2_PairingIndexBounds_Ent_FrameUnitLemmas_Sim_prod
import Theorems.hex_cb.hex_0a.Thm_Formalism_L2_PairingIndexBounds_Ent_FrameUnitLemmas_Sim_self_zpow
import Theorems.hex_b4.hex_f9.Thm_Formalism_L2_PairingIndexBounds_Ent_FrameUnitLemmas_place_arith
import Theorems.hex_a4.hex_f2.Thm_Formalism_L2_PairingIndexBounds_Ent_FrameUnitLemmas_det_DgX
import Theorems.hex_03.hex_15.Thm_Formalism_L2_PairingIndexBounds_Ent_FrameUnitLemmas_len_eq
import Theorems.hex_0d.hex_d2.Thm_Formalism_L2_PairingIndexBounds_Ent_FrameUnitLemmas_boxes
import Theorems.hex_73.hex_55.Thm_Formalism_L2_PairingIndexBounds_Ent_FrameUnitLemmas_sim_mF
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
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
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ea.hex_3c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Rep_inv
import Theorems.hex_bc.hex_9a.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Rep_mul
import Theorems.hex_70.hex_9b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Rep_pow
import Theorems.hex_b0.hex_cd.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Rep_zpow
import Theorems.hex_4a.hex_e7.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TmLin_apply
import Theorems.hex_64.hex_3b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TminusLin_apply
import Theorems.hex_8f.hex_d5.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TtLinF_apply
import Theorems.hex_4f.hex_7c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TtLin_apply
import Theorems.hex_ab.hex_c8.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_TtuLin_apply
import Theorems.hex_ae.hex_1c.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ZopLin_apply
import Theorems.hex_27.hex_da.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_ecalLin_apply
import Theorems.hex_df.hex_d7.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_yvLin_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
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
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TmLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TminusLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TtLinF_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TtLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.TtuLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.ZopLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.ecalLin_apply
attribute [local simp] Formalism.MainNotions.FormalGroupSystem.Pf.yvLin_apply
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
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.L2.G.Model.TS
attribute [local instance] Formalism.MainNotions.G.GAtP.ringO Formalism.MainNotions.G.GAtP.domO Formalism.MainNotions.G.GAtP.dvrO Formalism.MainNotions.G.GAtP.fieldK
  Formalism.MainNotions.G.GAtP.algOK
open FrameUnitLemmas
namespace Formalism.L2.PairingIndexBounds.Ent
theorem _root_.solution (hS : XShape) : XUnit := by
  intro p _ X Kc _ _ Oc hO hp j L L'' g g' hL hL'' i0 hi0
  have hr : ∀ v, i0 v ≤ X.G.P.m + 1 := fun v => by
    have h1 := hi0 v
    have h2 := (X.std v).two_r
    omega
  have hN : ∀ v, i0 v ≤ NJ X (j + 1) := fun v => by
    have h1 := hr v
    show i0 v ≤ X.G.P.m + 1 + (j + 1) * (X.t + 1)
    omega
  have hg : ∀ b : BX X, Sim Oc (p : Kc) (algebraMap X.G.Kf Kc (mF X j b (g b.1 : Matrix _ _ (X.G.P.Qq b.1))).det)
      (ordP (X.G.P.W b.1) p (g b.1 : Matrix (Fin ((X.Pj j).m + 1)) (Fin ((X.Pj j).m + 1)) (X.G.P.Qq b.1)).det) :=
    fun b => sim_mF X Kc Oc hO j b (g b.1)
  have hg' : ∀ b : BX X, Sim Oc (p : Kc)
      (algebraMap X.G.Kf Kc (mF X (j + 1) b (g' b.1 : Matrix _ _ (X.G.P.Qq b.1)) * DgX X X.G.Kf j i0 b.1).det)
      (ordP (X.G.P.W b.1) p
        (g' b.1 : Matrix (Fin ((X.Pj (j + 1)).m + 1)) (Fin ((X.Pj (j + 1)).m + 1)) (X.G.P.Qq b.1)).det + -(i0 b.1 : ℤ)) := by
    intro b
    rw [Matrix.det_mul, map_mul, det_DgX X X.G.Kf j i0 b.1 (hN b.1), map_zpow₀, map_natCast]
    exact (sim_mF X Kc Oc hO (j + 1) b (g' b.1)).mul hp (Sim.self_zpow _)
  have hU : Sim Oc (p : Kc) (numericalIdentityScalar X Kc j (fun v => g v) (fun v => g' v) i0)
      (∑ b : BX X, if IsOddPos b.2 then
        -(cX X j b : ℤ) * ordP (X.G.P.W b.1) p
            (g b.1 : Matrix (Fin ((X.Pj j).m + 1)) (Fin ((X.Pj j).m + 1)) (X.G.P.Qq b.1)).det +
          (cX X j b : ℤ) * (ordP (X.G.P.W b.1) p
            (g' b.1 : Matrix (Fin ((X.Pj (j + 1)).m + 1)) (Fin ((X.Pj (j + 1)).m + 1)) (X.G.P.Qq b.1)).det + -(i0 b.1 : ℤ))
        else (eX X j b : ℤ) * ordP (X.G.P.W b.1) p
            (g b.1 : Matrix (Fin ((X.Pj j).m + 1)) (Fin ((X.Pj j).m + 1)) (X.G.P.Qq b.1)).det +
          -((∑ k : Fin (cX X j b), min (X.colHt b.1 (j + 1) b.2 k.val) (i0 b.1) : ℕ) : ℤ)) := by
    unfold numericalIdentityScalar
    refine Sim.prod hp _ _ _ fun b _ => ?_
    split_ifs with h
    · exact ((hg b).zpow _).mul hp ((hg' b).pow _)
    · exact ((hg b).pow _).mul hp (Sim.self_zpow _)
  have h1 : Sim Oc (p : Kc) (algebraMap X.G.Kf Kc
      (∏ v : X.Pl, (p : X.G.Kf) ^ (Nprime (X.G.P.lam0 v) (X.w v) (j + 1) (i0 v))))
      (∑ v : X.Pl, Nprime (X.G.P.lam0 v) (X.w v) (j + 1) (i0 v)) := by
    simp only [map_prod, map_zpow₀, map_natCast]
    exact Sim.prod hp _ _ _ fun v _ => Sim.self_zpow _
  have h2 : Sim Oc (p : Kc) (algebraMap X.G.Kf Kc (∏ v : X.Pl, (p : X.G.Kf) ^ (X.vm v (j + 1) * len X v j L)))
      (∑ v : X.Pl, X.vm v (j + 1) * len X v j L) := by
    simp only [map_prod, map_zpow₀, map_natCast]
    exact Sim.prod hp _ _ _ fun v _ => Sim.self_zpow _
  have h3 : Sim Oc (p : Kc) (algebraMap X.G.Kf Kc (∏ v : X.Pl, (p : X.G.Kf) ^ (X.vm v (j + 1) * len X v (j + 1) L'')))
      (∑ v : X.Pl, X.vm v (j + 1) * len X v (j + 1) L'') := by
    simp only [map_prod, map_zpow₀, map_natCast]
    exact Sim.prod hp _ _ _ fun v _ => Sim.self_zpow _
  have h4 : Sim Oc (p : Kc) (algebraMap X.G.Kf Kc (sX X j (fun v => g v)))
      (∑ b : BX X, -(eJ X j b.1 b.2) * ordP (X.G.P.W b.1) p
        (g b.1 : Matrix (Fin ((X.Pj j).m + 1)) (Fin ((X.Pj j).m + 1)) (X.G.P.Qq b.1)).det) := by
    unfold sX
    simp only [map_prod, map_zpow₀]
    exact Sim.prod hp _ _ _ fun b _ => (hg b).zpow _
  have h5 : Sim Oc (p : Kc) (algebraMap X.G.Kf Kc
      (∏ b : BX X, (mF X (j + 1) b (g' b.1) * DgX X X.G.Kf j i0 b.1).det ^ (-(eJ X (j + 1) b.1 b.2))))
      (∑ b : BX X, -(eJ X (j + 1) b.1 b.2) * (ordP (X.G.P.W b.1) p
        (g' b.1 : Matrix (Fin ((X.Pj (j + 1)).m + 1)) (Fin ((X.Pj (j + 1)).m + 1)) (X.G.P.Qq b.1)).det + -(i0 b.1 : ℤ))) := by
    simp only [map_prod, map_zpow₀]
    exact Sim.prod hp _ _ _ fun b _ => (hg' b).zpow _
  rw [map_mul, map_mul, map_mul, map_mul, map_inv₀, map_inv₀]
  refine Sim.mem (π := (p : Kc)) (Sim.congr
    (((((h1.mul hp (h2.mul hp h3.inv)).mul hp h4).mul hp h5.inv)).mul hp hU) ?_)
  simp only [Fintype.sum_sigma, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [len_eq X v j L (g v) (hL v), len_eq X v (j + 1) L'' (g' v) (hL'' v)]
  rw [Finset.sum_neg_distrib]
  refine place_arith (fun s : Fin (X.G.P.n' v) => IsOddPos s) (X.w v (j + 1)) (eJ X j v) (eJ X (j + 1) v)
    (fun s => (cX X j ⟨v, s⟩ : ℤ)) (fun s => (eX X j ⟨v, s⟩ : ℤ))
    (fun s => ((∑ k : Fin (cX X j ⟨v, s⟩), min (X.colHt v (j + 1) s k.val) (i0 v) : ℕ) : ℤ))
    (fun s => ∑ a ∈ Finset.Icc 1 (i0 v), lamI (X.G.P.lam0 v) s a) _ _ (i0 v : ℤ) ?_ ?_
  · intro s hs
    obtain ⟨_, _, _, _, _, _, _, _, h9, _⟩ := hS p X j ⟨v, s⟩
    exact ⟨(h9 hs).1, (h9 hs).2, boxes X hS j ⟨v, s⟩ (i0 v) (hr v)⟩
  · intro s hs
    obtain ⟨_, _, _, _, _, _, _, _, _, h10⟩ := hS p X j ⟨v, s⟩
    exact h10 hs
end Formalism.L2.PairingIndexBounds.Ent
