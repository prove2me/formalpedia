-- Prove2me | solution 1 for Formalism.L2.SG.LocVolKap.kapX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:30:55.391626+00:00
-- url     : https://prove2.me/submissions/3f832d14-30d9-46b1-a65c-6d024e1aaa38

import Mathlib
import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_2a.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocVolKap
import Theorems.hex_c6.hex_d1.Thm_Formalism_L2_SG_LocVolKap_sc_mul
import Theorems.hex_ea.hex_47.Thm_Formalism_L2_SG_LocVolKap_sc_one
import Theorems.hex_be.hex_5c.Thm_Formalism_L2_SG_LocVolKap_sc_natCast
import Theorems.hex_3c.hex_8b.Thm_Formalism_L2_SG_LocVolKap_sc_smul_mem
import Theorems.hex_88.hex_e7.Thm_Formalism_L2_SG_LocVolKap_natCast_not_mem
import Theorems.hex_e6.hex_e3.Thm_Formalism_L2_SG_LocVolKap_inv_natCast_mem
import Theorems.hex_c7.hex_02.Thm_Formalism_L2_SG_LocVolKap_natCast_mem_int
import Theorems.hex_c8.hex_44.Thm_Formalism_L2_SG_LocVolKap_rhoV_sub
import Theorems.hex_ce.hex_12.Thm_Formalism_L2_SG_LocVolKap_rhoV_smul
import Theorems.hex_29.hex_7a.Thm_Formalism_L2_SG_LocVolKap_map_mulVec_rhoV
import Theorems.hex_1f.hex_2e.Thm_Formalism_L2_SG_LocVolKap_kap_smul_ratTup
import Theorems.hex_9b.hex_4b.Thm_Formalism_L2_SG_LocVolKap_ratTup_eq
import Theorems.hex_08.hex_07.Thm_Formalism_L2_SG_LocVolKap_fmat_mul
import Theorems.hex_bd.hex_8a.Thm_Formalism_L2_SG_LocVolKap_fmat_inv_mul
import Theorems.hex_8c.hex_12.Thm_Formalism_L2_SG_LocVolKap_fmat_mul_inv
import Theorems.hex_96.hex_a1.Thm_Formalism_L2_SG_LocVolKap_rhoV_mL
import Theorems.hex_e8.hex_c2.Thm_Formalism_L2_SG_LocVolKap_natCast_smul_mL
import Theorems.hex_b7.hex_d4.Thm_Formalism_L2_SG_LocVolKap_kset_inv
import Theorems.hex_0f.hex_1c.Thm_Formalism_L2_SG_LocVolKap_kset_mul
import Theorems.hex_94.hex_04.Thm_Formalism_L2_SG_LocVolKap_kap_fwd
import Theorems.hex_bd.hex_61.Thm_Formalism_L2_SG_LocVolKap_kap_K
import Theorems.hex_fe.hex_46.Thm_Formalism_L2_SG_LocVolKap_Bg_mem
import Theorems.hex_2c.hex_a7.Thm_Formalism_L2_SG_LocVolKap_gAt_dvd
import Theorems.hex_fa.hex_9a.Thm_Formalism_L2_SG_LocVolKap_locF_last
import Theorems.hex_a0.hex_a1.Thm_Formalism_L2_SG_LocVolKap_glob_diff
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocVolKap
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol Formalism.L2.SG.TypedSets Formalism.L2.SG.HidaSetting
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
open Formalism.BasicNotions
variable {D : D7} (X : HidaSetting D)
namespace Formalism.L2.SG.LocVolKap
theorem _root_.solution (_hb : Formalism.L2.SG.AdBridge.AdBridgeIso X.B.I) (u u' : D.what₂.Word) : KapX X u u' := by
  intro p
  refine ⟨kap X.B.I p.1 (X.xu u * (X.xu u')⁻¹),
    kap_K X.B.I p.1 _ (kset_mul X.B.I _ _ (X.xu_K u) (kset_inv X.B.I _ (X.xu_K u'))), ?_⟩
  intro a
  induction a using Fin.lastCases with
  | cast b =>
    refine ⟨0, zero_mem _, ?_⟩
    have hfix : X.B.I.fmat (X.xu u * (X.xu u')⁻¹) *ᵥ incl X.B.I (crdOf X.B.I X.ιE X.bas (X.eX b)) =
        incl X.B.I (crdOf X.B.I X.ιE X.bas (X.eX b)) := by
      have h1 : X.B.I.fmat (X.xu u')⁻¹ *ᵥ incl X.B.I (crdOf X.B.I X.ιE X.bas (X.eX b)) =
          incl X.B.I (crdOf X.B.I X.ιE X.bas (X.eX b)) := by
        conv_lhs => rw [← (X.xu_fix u' b).1]
        rw [Matrix.mulVec_mulVec, fmat_inv_mul, Matrix.one_mulVec]
      rw [fmat_mul, ← Matrix.mulVec_mulVec, h1, (X.xu_fix u b).1]
    have heq : (kap X.B.I p.1 (X.xu u * (X.xu u')⁻¹) • ratTup (F := X.B.I.F) (Fv X.B.I.F p.1) (F0 (frameOf X u')))
        (Fin.castSucc b) = ratTup (F := X.B.I.F) (Fv X.B.I.F p.1) (F0 (frameOf X u)) (Fin.castSucc b) := by
      rw [kap_smul_ratTup, ratTup_eq]
      simp only [F0, frameOf, Fin.snoc_castSucc]
      rw [hfix]
    simp only [locF, heq, sub_self, smul_zero]
  | last =>
    obtain ⟨c1, hc1, hm1⟩ := X.xu_z u
    obtain ⟨c2, hc2, hm2⟩ := X.xu_z u'
    have hm : ((c1 * c2 : ℕ) : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) •
        ((X.B.I.fmat (X.xu u')⁻¹ *ᵥ incl X.B.I (crdOf X.B.I X.ιE X.bas (X.zu u')) - X.z0) -
          (X.B.I.fmat (X.xu u)⁻¹ *ᵥ incl X.B.I (crdOf X.B.I X.ιE X.bas (X.zu u)) - X.z0)) ∈
        mL X.B.I X.B.g := by
      have h := sub_mem (natCast_smul_mL X.B.I _ c1 _ hm2) (natCast_smul_mL X.B.I _ c2 _ hm1)
      convert h using 1
      rw [smul_sub, Nat.cast_mul, mul_smul, mul_comm (c1 : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F), mul_smul]
    obtain ⟨y0, hy0, hy0e⟩ := rhoV_mL X.B.I p.1 _ _ hm
    have hy1 := kap_fwd X.B.I p.1 _ (X.xu_K u) y0 hy0
    have hc : ((c1 * c2 : ℕ) : 𝓞 X.B.I.F) ∉ p.1.asIdeal :=
      natCast_not_mem p.1 _ X.B.g (Nat.Coprime.mul_left hc1 hc2) (Bg_mem X p)
    obtain ⟨hdi, hc0⟩ := inv_natCast_mem p.1 _ hc
    obtain ⟨k, hk⟩ := gAt_dvd X p.1
    refine ⟨sc (E := X.B.I.E) p.1 (k : Fv X.B.I.F p.1) • sc (E := X.B.I.E) p.1 ((c1 * c2 : ℕ) : Fv X.B.I.F p.1)⁻¹ •
      ((X.B.I.fmat (X.xu u)).map (rhoE X.B.I p.1) *ᵥ y0),
      sc_smul_mem p.1 _ _ (natCast_mem_int p.1 k) _ (sc_smul_mem p.1 _ _ hdi _ hy1), ?_⟩
    rw [locF_last, locF_last, kap_smul_ratTup, ratTup_eq, ← rhoV_sub]
    simp only [F0, frameOf, Fin.snoc_last]
    rw [fmat_mul, glob_diff _ _ _ (fmat_mul_inv X.B.I (X.xu u)) _ _ X.z0]
    have key : sc (E := X.B.I.E) p.1 ((c1 * c2 : ℕ) : Fv X.B.I.F p.1) •
        rhoV X.B.I p.1 (X.B.I.fmat (X.xu u) *ᵥ
          ((X.B.I.fmat (X.xu u')⁻¹ *ᵥ incl X.B.I (crdOf X.B.I X.ιE X.bas (X.zu u')) - X.z0) -
            (X.B.I.fmat (X.xu u)⁻¹ *ᵥ incl X.B.I (crdOf X.B.I X.ιE X.bas (X.zu u)) - X.z0))) =
        sc (E := X.B.I.E) p.1 (X.B.g : Fv X.B.I.F p.1) • ((X.B.I.fmat (X.xu u)).map (rhoE X.B.I p.1) *ᵥ y0) := by
      rw [sc_natCast, ← map_natCast (rhoE X.B.I p.1), ← rhoV_smul, ← Matrix.mulVec_smul,
        ← map_mulVec_rhoV, hy0e, Matrix.mulVec_smul]
    have hcc : sc (E := X.B.I.E) p.1 ((c1 * c2 : ℕ) : Fv X.B.I.F p.1)⁻¹ *
        sc (E := X.B.I.E) p.1 ((c1 * c2 : ℕ) : Fv X.B.I.F p.1) = 1 := by
      rw [← sc_mul, inv_mul_cancel₀ hc0, sc_one]
    rw [← one_smul (Fv X.B.I.F p.1 ⊗[X.B.I.F] X.B.I.E) (rhoV X.B.I p.1 _), ← hcc, mul_smul, key]
    simp only [smul_smul]
    congr 1
    rw [hk, Nat.cast_mul (gAt X p.1) k, sc_mul]
    ring
end Formalism.L2.SG.LocVolKap
