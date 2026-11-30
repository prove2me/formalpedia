-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork.firstIso_backward_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:50:11.007027+00:00
-- url     : https://prove2.me/submissions/2b81bcbf-92fe-4f37-b0ee-56f3a5e7b194

import Definitions.hex_b9.hex_a0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_FirstIsoLinear
import Definitions.hex_6c.hex_4f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_DeterminantUnitTheta_SelfDualLatticesOneOrbit
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_bd.hex_be.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_LL_dg_smul
import Theorems.hex_ee.hex_5d.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_laM_equiv
import Theorems.hex_86.hex_b7.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_laM_mk
import Theorems.hex_4c.hex_35.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_thEquiv_spec
import Theorems.hex_d5.hex_6b.Thm_Formalism_L2_SG_LocalCountModules_ThetaMbe0GWork_unit_zzm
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
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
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
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA Formalism.L2.SG.LocalCountModules.LocCntCommon
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
namespace Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
theorem _root_.solution : FirstIsometryBackward := by
  intro F _ _ _ E _ _ _ _ M g hs r T T' TT Zh₁ Zh₂ Z₁ Z₂ Zσ₁ Zσ₂ H₁ H₂ hK γ
  obtain ⟨-, -, hTT, hZ₁, -, hu₁, -⟩ := H₁
  obtain ⟨-, -, -, hZ₂, -, hu₂, -⟩ := H₂
  have hLa : ∀ l x : Fin (r + 1) → M.R, γ.1 (Submodule.Quotient.mk l) = Submodule.Quotient.mk x →
      laG (ZZm g Zh₂ T T') x = laG (ZZm g Zh₁ T T') l := by
    intro l x h
    rw [← laM_mk Zh₂ T T' Z₂ hZ₂ (unit_zzm hs Zh₂ T T' hu₂), ← laM_mk Zh₁ T T' Z₁ hZ₁ (unit_zzm hs Zh₁ T T' hu₁),
      ← h]
    exact laM_equiv hs T T' Zh₁ Zh₂ Z₁ Z₂ hZ₁ hZ₂ hu₁ hu₂ hK γ.1.toLinearMap γ.2.1 _
  have hpt : ∀ (η : M.R) (l x : Fin (r + 1) → M.R), γ.1 (Submodule.Quotient.mk l) = Submodule.Quotient.mk x →
      γ.1 (Submodule.Quotient.mk (η • eV r + q2 hs • l)) = Submodule.Quotient.mk (η • eV r + q2 hs • x) := by
    intro η l x h
    rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul, map_add, map_smul,
      map_smul, h, show (Submodule.Quotient.mk (eV r) : MbMod Z₁.Z) = eCl Z₁.Z from rfl, γ.2.2]
    rfl
  refine ⟨thEquiv hs TT γ, ?_, ?_, fun l l₂ h => thEquiv_spec hs TT γ h⟩
  · intro c l l₂ h
    obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (γ.1 (Submodule.Quotient.mk l))
    have h1 := thEquiv_spec hs TT γ hw.symm
    rw [h1, quotientMk_eq_iff_sub_mem_LL] at h
    have h2 : γ.1 (Submodule.Quotient.mk (dgR hs c • l)) = Submodule.Quotient.mk (dgR hs c • w) := by
      rw [Submodule.Quotient.mk_smul, map_smul, ← hw, Submodule.Quotient.mk_smul]
    rw [thEquiv_spec hs TT γ h2, quotientMk_eq_iff_sub_mem_LL, ← smul_sub]
    exact LL_dg_smul hs Z₂ TT c h
  · ext ⟨d, d', η, t⟩
    constructor
    · rintro ⟨_, ⟨l, η₀, rfl⟩, he⟩
      obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (γ.1 (Submodule.Quotient.mk l))
      refine ⟨w, η₀, ?_⟩
      rw [← he]
      simp only [Prod.mk.injEq]
      exact ⟨thEquiv_spec hs TT γ (hpt η₀ l w hw.symm), thEquiv_spec hs TT γ hw.symm, trivial,
        (hLa l w hw.symm).symm⟩
    · rintro ⟨x, η₀, he⟩
      obtain ⟨l, hl⟩ := Submodule.Quotient.mk_surjective _ (γ.1.symm (Submodule.Quotient.mk x))
      have hx : γ.1 (Submodule.Quotient.mk l) = Submodule.Quotient.mk x := by
        rw [hl, LinearEquiv.apply_symm_apply]
      refine ⟨(mk1 hs Z₁ TT (η₀ • eV r + q2 hs • l), mk1 hs Z₁ TT l, η₀, laG (ZZm g Zh₁ T T') l), ⟨l, η₀, rfl⟩, ?_⟩
      rw [he]
      simp only [Prod.mk.injEq]
      exact ⟨thEquiv_spec hs TT γ (hpt η₀ l x hx), thEquiv_spec hs TT γ hx, trivial, (hLa l x hx).symm⟩
end Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
