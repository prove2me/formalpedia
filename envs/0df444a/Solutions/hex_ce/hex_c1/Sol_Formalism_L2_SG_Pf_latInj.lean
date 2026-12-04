-- Prove2me | solution 1 for Formalism.L2.SG.Pf.latInj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:03:24.292225+00:00
-- url     : https://prove2.me/submissions/0f76ec7e-6c71-4395-99c6-558d2bb0c214

import Mathlib
import Definitions.hex_72.hex_ba.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_FullExists
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_f8.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdelicClassFiniteness_DictAll
import Definitions.hex_17.hex_d1.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitRow
import Definitions.hex_0e.hex_ac.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDictZ
import Definitions.hex_58.hex_7d.Def_Lemmata_GeneralBFactThirdTerForm_Imports
import Definitions.hex_85.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LatDict
import Theorems.hex_ca.hex_1b.Thm_Formalism_L2_SG_Pf_LatDict_mem_latOf
import Theorems.hex_32.hex_c4.Thm_Formalism_L2_SG_Pf_LatDict_gW_isom
import Theorems.hex_7c.hex_5f.Thm_Formalism_L2_SG_Pf_LatDict_gW_e
import Theorems.hex_e0.hex_3d.Thm_Formalism_L2_SG_Pf_LatDict_gW_f
import Theorems.hex_4d.hex_0f.Thm_Formalism_L2_SG_Pf_LatDict_stabilizer_fix_anisotropic
import Theorems.hex_9a.hex_3c.Thm_Formalism_L2_SG_Pf_LatDict_gW_gW
import Theorems.hex_3e.hex_7c.Thm_Formalism_L2_SG_Pf_LatDict_gW_mem
import Theorems.hex_11.hex_5e.Thm_Formalism_L2_SG_Pf_LatDict_ratMat_crd
import Theorems.hex_d6.hex_bf.Thm_Formalism_L2_SG_Pf_LatDict_ratGL_UJ
import Theorems.hex_94.hex_25.Thm_Formalism_L2_SG_Pf_LatDict_fmat_rfinU
import Theorems.hex_40.hex_9c.Thm_Formalism_L2_SG_Pf_LatDict_iotaF_ratGam
import Theorems.hex_e5.hex_f0.Thm_Formalism_L2_SG_Pf_LatDict_stab_symm
import Theorems.hex_8f.hex_22.Thm_Formalism_L2_SG_Pf_LatDict_kset_iff
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_8b.hex_7e.Thm_Formalism_DoubleCosetMeasures_P_mem_latOf
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_0a.hex_8a.Thm_Formalism_L2_SG_Pf_unitaryCongruence_fmat_inv_mul
import Theorems.hex_00.hex_1a.Thm_Formalism_L2_SG_Pf_unitaryCongruence_fmat_mul
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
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
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
import Theorems.hex_3a.hex_38.Thm_PIW_AdelClassFin_DictGen_fmat_inv_mul
import Theorems.hex_d6.hex_46.Thm_PIW_AdelClassFin_lattice_map_injective
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_74.hex_4a.Thm_PI_GGMirBoundW_blkM_cc
import Theorems.hex_d6.hex_25.Thm_PI_GGMirBoundW_blkM_cl
import Theorems.hex_01.hex_76.Thm_PI_GGMirBoundW_blkM_lc
import Theorems.hex_85.hex_fd.Thm_PI_GGMirBoundW_blkM_ll
import Theorems.hex_58.hex_ec.Thm_PI_GGMirBoundW_colM_cc
import Theorems.hex_ce.hex_c8.Thm_PI_GGMirBoundW_colM_cl
import Theorems.hex_2e.hex_eb.Thm_PI_GGMirBoundW_colM_lc
import Theorems.hex_56.hex_4e.Thm_PI_GGMirBoundW_colM_ll
import Theorems.hex_eb.hex_f9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_key
import Theorems.hex_f0.hex_7f.Thm_PI_WAU_B_fmat_inv_mul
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
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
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
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
attribute [local simp] PI.GGMirBoundW.blkM_cc
attribute [local simp] PI.GGMirBoundW.blkM_cl
attribute [local simp] PI.GGMirBoundW.blkM_lc
attribute [local simp] PI.GGMirBoundW.blkM_ll
attribute [local simp] PI.GGMirBoundW.colM_cc
attribute [local simp] PI.GGMirBoundW.colM_cl
attribute [local simp] PI.GGMirBoundW.colM_lc
attribute [local simp] PI.GGMirBoundW.colM_ll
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
open scoped Classical TensorProduct
open Matrix
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.Pf.Level
set_option linter.dupNamespace false
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open LatDict
namespace Formalism.L2.SG.Pf
theorem _root_.solution {D : D7} (X : HidaSetting D) (u : D.what₂.Word) : LatInj X u := by
  intro h h' Λ Λ' hΛ hΛ' hE
  obtain ⟨γ, hγ, hγΛ⟩ := hE
  have hγ' := stab_symm X u hγ
  have hmap : ∀ y ∈ latOf X u h, γ y ∈ latOf X u h' := by
    intro y hy
    have hy' : y ∈ Λ := by rw [← SetLike.mem_coe, hΛ]; exact hy
    have h2 : γ y ∈ Λ' := by rw [← hγΛ]; exact ⟨y, hy', rfl⟩
    rw [← SetLike.mem_coe, hΛ'] at h2
    exact h2
  have hmap' : ∀ y ∈ latOf X u h', γ.symm y ∈ latOf X u h := by
    intro y hy
    have hy' : y ∈ Λ' := by rw [← SetLike.mem_coe, hΛ']; exact hy
    rw [← hγΛ] at hy'
    obtain ⟨x, hx, hxy⟩ := hy'
    have e : γ.symm y = x := by rw [← hxy]; simp
    rw [e, ← hΛ]
    exact hx
  have h1 : gW X γ ∘ₗ gW X γ.symm = LinearMap.id :=
    LinearMap.ext fun y => gW_gW X u hγ hγ' (fun w => γ.apply_symm_apply w) y
  have h2 : gW X γ.symm ∘ₗ gW X γ = LinearMap.id :=
    LinearMap.ext fun y => gW_gW X u hγ' hγ (fun w => γ.symm_apply_apply w) y
  have hM := ratGL_UJ X (gW X γ) (gW X γ.symm) h1 h2 (gW_isom X u hγ)
  have hfix : ∀ y ∈ fixSet X u, ((ratGL X (gW X γ) (gW X γ.symm) h1 h2 : GL (Fin X.B.I.n) X.B.I.E) :
      Matrix (Fin X.B.I.n) (Fin X.B.I.n) X.B.I.E) *ᵥ y = y := by
    rintro y ((⟨a, rfl⟩ | ⟨a, rfl⟩) | hy)
    · show ratMat X (gW X γ) *ᵥ X.crd (X.eX a) = X.crd (X.eX a)
      rw [ratMat_crd, gW_e]
    · show ratMat X (gW X γ) *ᵥ X.crd (X.fY a) = X.crd (X.fY a)
      rw [ratMat_crd, gW_f]
    · rw [Set.mem_singleton_iff] at hy
      subst hy
      show ratMat X (gW X γ) *ᵥ X.crd (X.zu u) = X.crd (X.zu u)
      rw [ratMat_crd, stabilizer_fix_anisotropic X u hγ]
  set c := ratGam X u _ hM hfix with hc
  have e2 : ∀ y, X.B.I.fmat (rfinU X _ hM)⁻¹ *ᵥ incl X.B.I (X.crd y) = incl X.B.I (X.crd (gW X γ.symm y)) := by
    intro y
    have h3 : X.B.I.fmat (rfinU X _ hM) *ᵥ incl X.B.I (X.crd (gW X γ.symm y)) = incl X.B.I (X.crd y) := by
      rw [fmat_rfinU]
      have h4 : incl X.B.I (ratMat X (gW X γ) *ᵥ X.crd (gW X γ.symm y)) =
          (ratMat X (gW X γ)).map (Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F)) *ᵥ
            incl X.B.I (X.crd (gW X γ.symm y)) := by
        funext i
        exact RingHom.map_mulVec (Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F)) (ratMat X (gW X γ))
          (X.crd (gW X γ.symm y)) i
      show (ratMat X (gW X γ)).map (Formalism.UG.inclE (F := X.B.I.F) (Af X.B.I.F)) *ᵥ
          incl X.B.I (X.crd (gW X γ.symm y)) = _
      rw [← h4, ratMat_crd, gW_gW X u hγ hγ' (fun w => γ.apply_symm_apply w) y]
    rw [← h3, mulVec_mulVec, fmat_inv_mul, one_mulVec]
  have hlat : ∀ y, y ∈ latOf X u (iotaF X u c * h) ↔ y ∈ latOf X u h' := by
    intro y
    have e : (((iotaF X u c * h : Hfin X u) : X.B.I.Gf) * X.xu u)⁻¹ =
        ((h : X.B.I.Gf) * X.xu u)⁻¹ * (rfinU X _ hM)⁻¹ := by
      rw [Subgroup.coe_mul, hc, iotaF_ratGam]
      group
    rw [mem_latOf, mem_latOf]
    show X.B.I.fmat ((((iotaF X u c * h : Hfin X u) : X.B.I.Gf) * X.xu u)⁻¹) *ᵥ incl X.B.I (X.crd y) ∈ X.B.I.Lf ↔ _
    rw [e, fmat_mul, ← mulVec_mulVec, e2, ← mem_latOf, ← mem_latOf]
    constructor
    · intro hy
      have h5 := gW_mem X u h h' hmap hy
      rwa [gW_gW X u hγ hγ' (fun w => γ.apply_symm_apply w) y] at h5
    · intro hy
      exact gW_mem X u h' h hmap' hy
  have hL : PIW.AdelClassFin.abelian₂ X.B.I (((iotaF X u c * h : Hfin X u) : X.B.I.Gf) * X.xu u) =
      PIW.AdelClassFin.abelian₂ X.B.I ((h' : X.B.I.Gf) * X.xu u) := by
    ext v
    show X.B.I.fmat _ *ᵥ PIW.AdelClassFin.iv X.B.I v ∈ X.B.I.Lf ↔ X.B.I.fmat _ *ᵥ PIW.AdelClassFin.iv X.B.I v ∈ X.B.I.Lf
    have e : PIW.AdelClassFin.iv X.B.I v = incl X.B.I (X.crd (toV X v)) := by rw [crd_toV]; rfl
    rw [e]
    exact hlat (toV X v)
  obtain ⟨k0, hk0, hk0eq⟩ := PIW.AdelClassFin.lattice_map_injective X.B.I _ _ hL
  refine ⟨c, (iotaF X u c * h)⁻¹ * h', by group, ?_⟩
  have hcoe : ((h * ((iotaF X u c * h)⁻¹ * h') : Hfin X u) : X.B.I.Gf) * X.xu u =
      ((h : X.B.I.Gf) * X.xu u) * k0 := by
    have key : (h' : X.B.I.Gf) =
        ((iotaF X u c : Hfin X u) : X.B.I.Gf) * (h : X.B.I.Gf) * X.xu u * k0 * (X.xu u)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq, hk0eq]
      simp only [Subgroup.coe_mul]
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    rw [key]
    group
  ext y
  show X.B.I.fmat ((((h * ((iotaF X u c * h)⁻¹ * h') : Hfin X u) : X.B.I.Gf) * X.xu u)⁻¹) *ᵥ
      incl X.B.I (X.crd y) ∈ X.B.I.Lf ↔ X.B.I.fmat (((h : X.B.I.Gf) * X.xu u)⁻¹) *ᵥ incl X.B.I (X.crd y) ∈ X.B.I.Lf
  rw [hcoe, _root_.mul_inv_rev, fmat_mul, ← mulVec_mulVec]
  exact kset_iff X hk0 _
end Formalism.L2.SG.Pf
