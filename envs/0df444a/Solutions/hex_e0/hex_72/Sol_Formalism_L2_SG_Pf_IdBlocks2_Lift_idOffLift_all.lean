-- Prove2me | solution 1 for Formalism.L2.SG.Pf.IdBlocks2.Lift.idOffLift_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T17:41:18.616737+00:00
-- url     : https://prove2.me/submissions/d6ab55da-ad9c-4673-a96c-a397568b2e45

import Definitions.hex_58.hex_0e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_DistinctWordsDistinctParameters
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_2d.hex_41.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagClassConstancy_FlagOfInSFRight
import Definitions.hex_b9.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SubOneMulVecFix
import Definitions.hex_cb.hex_5e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LeviTens
import Definitions.hex_9a.hex_7b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdCellOffCHoldsOfVol
import Theorems.hex_1e.hex_ed.Thm_Formalism_L2_SG_Pf_IdBlocks2_Conj_inSF_of_isId
import Theorems.hex_ba.hex_08.Thm_Formalism_L2_SG_Pf_IdBlocks2_Conj_real_of_ratLink
import Theorems.hex_91.hex_61.Thm_Formalism_L2_SG_Pf_IdBlocks2_Conj_idOffConj_all
import Theorems.hex_12.hex_d6.Thm_Formalism_L2_SG_Pf_IdBlocks2_Lift_inv_maps
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_e5.hex_b2.Thm_Formalism_HermitianLatticeCounting_P_S4aux_orth_span
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_75.hex_48.Thm_Formalism_L2_SG_Pf_IdBlocks2_UkEmb_one_mat
import Theorems.hex_b0.hex_fd.Thm_Formalism_L2_SG_Pf_UkEmb_one_mat
import Theorems.hex_28.hex_77.Thm_Formalism_L2_SG_PoincareInHH_Cut_hJ_sub_right
import Theorems.hex_15.hex_58.Thm_Formalism_L2_S_locC_Fp
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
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
import Theorems.hex_89.hex_c6.Thm_P2M_Formalism_L2_SG_Pf_IdBlocks2_HW_jm_allPos__3cbf24085a59
import Theorems.hex_6a.hex_9c.Thm_P2M_PI_SchurPlaces_jm_allPos__64508e47fe52
import Theorems.hex_95.hex_c3.Thm_PI_SchurPlaces_Geo_hJ_add_left
import Theorems.hex_2d.hex_40.Thm_PI_SchurPlaces_Geo_hJ_add_right
import Theorems.hex_7c.hex_a3.Thm_PI_SchurPlaces_Geo_hJ_rvc
import Theorems.hex_5c.hex_41.Thm_PI_SchurPlaces_Geo_hJ_rvc_zero
import Theorems.hex_fc.hex_89.Thm_PI_SchurPlaces_Geo_hJ_smul_left
import Theorems.hex_f0.hex_f1.Thm_PI_SchurPlaces_Geo_hJ_smul_right
import Theorems.hex_85.hex_ca.Thm_PI_SchurPlaces_Geo_hJ_sub_right
import Theorems.hex_1f.hex_27.Thm_PI_SchurPlaces_Geo_hJ_sum_left
import Theorems.hex_f9.hex_f4.Thm_PI_SchurPlaces_Geo_hJ_sum_right
import Theorems.hex_1b.hex_ce.Thm_PI_SchurPlaces_Geo_hJ_symm
import Theorems.hex_13.hex_4d.Thm_PI_SchurPlaces_Geo_hJ_unitary
import Theorems.hex_40.hex_51.Thm_PI_SchurPlaces_Geo_orth_span
import Theorems.hex_8b.hex_01.Thm_PI_SchurPlaces_Geo_rvc_add
import Theorems.hex_ab.hex_b0.Thm_PI_SchurPlaces_LeviLA_hJ_add_left
import Theorems.hex_7e.hex_b3.Thm_PI_SchurPlaces_LeviLA_hJ_add_right
import Theorems.hex_34.hex_97.Thm_PI_SchurPlaces_LeviLA_hJ_smul_left
import Theorems.hex_33.hex_a0.Thm_PI_SchurPlaces_LeviLA_hJ_smul_right
import Theorems.hex_d5.hex_68.Thm_PI_SchurPlaces_LeviLA_hJ_sum_left
import Theorems.hex_da.hex_ff.Thm_PI_SchurPlaces_LeviLA_hJ_sum_right
import Theorems.hex_56.hex_46.Thm_PI_SchurPlaces_leviTens
import Theorems.hex_80.hex_87.Thm_PI_SchurPlaces_wfrSpan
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.L2.S.locC_Fp
attribute [local simp] Formalism.L2.S.ptEquiv_apply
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
open Matrix Formalism.L2.SG.HidaSetting
open scoped Classical
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
open scoped Classical
open MeasureTheory NumberField Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
  Formalism.L2.SG.PoincareInHH.PoincareSetting
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.IdBlocks2 Formalism.L2.SG.Pf.IdBlocks2.Lift
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open PI.SchurPlaces.Geo
namespace Formalism.L2.SG.Pf.IdBlocks2.Lift
theorem _root_.solution {D : D7} (X : HidaSetting D) (u u' : D.what₂.Word)
    (what₂ rows' : Finset (Submodule (𝓞 D.host.E) (VS D).V)) :
    Formalism.L2.SG.Pf.IdBlocks2.Geo.IdOffLift (X.Fu u) (X.Fu u') what₂ rows' (X := X) := by
  intro hu t ht v
  obtain ⟨hre, hrz⟩ := Conj.inSF_of_isId t ht
  have hx : RatLink X t.pt t.lin := t.rep.2.1
  have hxi : RatLink X t.pt⁻¹ t.lin⁻¹ := Formalism.L2.SG.TermOp.Vanish.ratLink_inv X hx
  have hXtop : Conj.Xl X D.R.rS = Submodule.span D.host.E (Set.range X.eX) := by
    rw [Conj.Xl, Formalism.L2.SG.Pf.range_eq_image_lt]
  have hXinv : ∀ w ∈ Submodule.span D.host.E (Set.range X.eX),
      t.lin⁻¹ w ∈ Submodule.span D.host.E (Set.range X.eX) := by
    intro w hw
    rw [← hXtop] at hw ⊢
    exact inv_maps X t.lin hre _ w hw
  have hEX : ∀ c : Fin D.R.rS, X.eX c ∈ Submodule.span D.host.E (Set.range X.eX) :=
    fun c => Submodule.subset_span ⟨c, rfl⟩
  set ε := X.B.I.ε v with hε
  have hU : (uMat (t.pt.1 v))ᴴ * Formalism.REAL.Jm ε * uMat (t.pt.1 v) = Formalism.REAL.Jm ε := (t.pt.1 v).2
  have hgg : uMat (t.pt.1 v) * uMat (t.pt.1⁻¹ v) = 1 := by simp [uMat]
  have hγi : ∀ p, uMat (t.pt.1⁻¹ v) *ᵥ rvc X v p = rvc X v (t.lin⁻¹ p) :=
    fun p => Conj.real_of_ratLink X v hxi p
  have hmove : ∀ p y, hJ ε (rvc X v p) (uMat (t.pt.1 v) *ᵥ y) = hJ ε (rvc X v (t.lin⁻¹ p)) y := by
    intro p y
    rw [← hγi, ← hJ_unitary ε hU (uMat (t.pt.1⁻¹ v) *ᵥ rvc X v p) y, Matrix.mulVec_mulVec, hgg,
      Matrix.one_mulVec]
  have hperpE : ∀ b, ∀ p ∈ Submodule.span D.host.E (Set.range X.eX), hJ ε (rvc X v p) (X.wfr u' v b) = 0 :=
    fun b => orth_span X v (X.wfr u' v b) (by rintro _ ⟨a, rfl⟩; exact ((X.wfr_perp u' v b).1 a).1)

  have hyE : ∀ c b, hJ ε (rvc X v (X.eX c)) (uMat (t.pt.1 v) *ᵥ X.wfr u' v b) = 0 := by
    intro c b
    rw [hmove]
    exact hperpE b _ (hXinv _ (hEX c))
  have hyZ : ∀ b, hJ ε (rvc X v (X.zu u)) (uMat (t.pt.1 v) *ᵥ X.wfr u' v b) = 0 := by
    intro b
    rw [hmove]
    have hd : t.lin⁻¹ (X.zu u) - X.zu u' ∈ Submodule.span D.host.E (Set.range X.eX) := by
      have e : t.lin⁻¹ (X.zu u) - X.zu u' = -(t.lin⁻¹ (t.lin (X.zu u') - X.zu u)) := by
        rw [map_sub]
        have : t.lin⁻¹ (t.lin (X.zu u')) = X.zu u' := t.lin.symm_apply_apply _
        rw [this, neg_sub]
      rw [e]
      exact Submodule.neg_mem _ (hXinv _ hrz)
    have e2 : t.lin⁻¹ (X.zu u) = X.zu u' + (t.lin⁻¹ (X.zu u) - X.zu u') := by abel
    rw [e2, rvc_add, hJ_add_left, hperpE b _ hd, add_zero]
    exact (X.wfr_perp u' v b).2

  have hee : ∀ a c, hJ ε (rvc X v (X.eX a)) (rvc X v (X.eX c)) = 0 := fun a c => hJ_rvc_zero X v (X.ee a c)
  have hfe : ∀ a c, hJ ε (rvc X v (X.fY a)) (rvc X v (X.eX c)) = if c = a then 1 else 0 := by
    intro a c
    rw [hJ_symm, hJ_rvc, X.ef c a]
    split_ifs <;> simp
  have hze : ∀ c, hJ ε (rvc X v (X.zu u)) (rvc X v (X.eX c)) = 0 := by
    intro c
    rw [hJ_symm, hJ_rvc_zero X v (X.zu_orth u c).1, star_zero]
  have hwe : ∀ b c, hJ ε (X.wfr u v b) (rvc X v (X.eX c)) = 0 := by
    intro b c
    have h0 : hJ ε (rvc X v (X.eX c)) (X.wfr u v b) = 0 := ((X.wfr_perp u v b).1 c).1
    rw [hJ_symm, h0, star_zero]

  let y : Fin D.R.k → Fin X.B.I.n → ℂ := fun b => uMat (t.pt.1 v) *ᵥ X.wfr u' v b
  let ξ : Fin D.R.k → Fin X.B.I.n → ℂ := fun b => ∑ c, hJ ε (rvc X v (X.fY c)) (y b) • rvc X v (X.eX c)
  let A : Matrix (Fin D.R.k) (Fin D.R.k) ℂ := Matrix.of fun c b => hJ ε (X.wfr u v c) (y b)
  have hexp : ∀ b w, hJ ε w (y b - ξ b) =
      hJ ε w (y b) - ∑ c, hJ ε (rvc X v (X.fY c)) (y b) * hJ ε w (rvc X v (X.eX c)) := by
    intro b w
    simp only [ξ]
    rw [hJ_sub_right, hJ_sum_right]
    simp_rw [hJ_smul_right]
  have hdec : ∀ b, y b = ξ b + ∑ c, A c b • X.wfr u v c := by
    intro b
    have h1 := PI.SchurPlaces.wfrSpan D X u v (y b - ξ b) (fun a' => ⟨?_, ?_⟩) ?_
    rotate_left
    · show hJ ε (rvc X v (X.eX a')) _ = 0
      rw [hexp, hyE a' b]
      simp [hee]
    · show hJ ε (rvc X v (X.fY a')) _ = 0
      rw [hexp]
      simp_rw [hfe]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_self]
    · show hJ ε (rvc X v (X.zu u)) _ = 0
      rw [hexp, hyZ b]
      simp [hze]
    have hcoef : ∀ c, hJ ε (X.wfr u v c) (y b - ξ b) = A c b := by
      intro c
      rw [hexp]
      simp only [hwe, mul_zero, Finset.sum_const_zero, sub_zero]
      rfl
    have hsum : ∑ c, hJ ε (X.wfr u v c) (y b - ξ b) • X.wfr u v c = ∑ c, A c b • X.wfr u v c :=
      Finset.sum_congr rfl fun c _ => by rw [hcoef c]
    calc y b = ξ b + (y b - ξ b) := by abel
      _ = ξ b + ∑ c, A c b • X.wfr u v c := by rw [h1, hsum]

  have hξy : ∀ a b, hJ ε (ξ a) (y b) = 0 := by
    intro a b
    simp only [ξ]
    rw [hJ_sum_left]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [hJ_smul_left, hyE c b, mul_zero]
  have hyξ : ∀ a b, hJ ε (y a) (ξ b) = 0 := by
    intro a b
    rw [hJ_symm]
    simp only [ξ]
    rw [hJ_sum_left]
    have : ∑ c, hJ ε ((hJ ε (rvc X v (X.fY c)) (y b)) • rvc X v (X.eX c)) (y a) = 0 :=
      Finset.sum_eq_zero fun c _ => by rw [hJ_smul_left, hyE c a, mul_zero]
    rw [this, star_zero]

  have hAA : Aᴴ * A = 1 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.conjTranspose_apply]
    calc ∑ c, star (A c a) * A c b = hJ ε (∑ c, A c a • X.wfr u v c) (y b) := by
          rw [hJ_sum_left]
          simp_rw [hJ_smul_left]
          rfl
      _ = hJ ε (y a) (y b) := by
          have e : y a = ξ a + ∑ c, A c a • X.wfr u v c := hdec a
          conv_rhs => rw [e]
          rw [hJ_add_left, hξy, zero_add]
      _ = _ := by
          simp only [y]
          rw [hJ_unitary ε hU]
          exact X.wfr_on u' v a b
  have hA : A ∈ Formalism.REAL.Kset (allPos D.R.k) := by
    refine ⟨?_, by rw [Formalism.L2.SG.Pf.IdBlocks2.HW.jm_allPos', Matrix.mul_one, Matrix.one_mul]⟩
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    exact hAA
  refine ⟨A, hA, fun h hh hsupp x => ?_⟩
  have hS : t.pt.1⁻¹ * h * t.pt.1 ∈ X.SinfU u' :=
    ((Conj.idOffConj_all X u u' what₂ rows' hu t ht).1 h (hinf_le_sinf X u h hh)).1
  rw [PI.SchurPlaces.leviTens D X u' _ hS x]
  congr 1
  funext w
  have hm : uMat ((t.pt.1⁻¹ * h * t.pt.1) w) = uMat (t.pt.1⁻¹ w) * uMat (h w) * uMat (t.pt.1 w) := by
    simp [uMat]
  by_cases hw : w = v
  · subst hw
    rw [Function.update_self]
    congr 2

    set H := uMat (h w) with hHdef
    have hHE : ∀ c, H *ᵥ rvc X w (X.eX c) = rvc X w (X.eX c) :=
      fun c => hh w (X.eR c) (Or.inl (Or.inl ⟨c, rfl⟩))
    have hHU : Hᴴ * Formalism.REAL.Jm ε * H = Formalism.REAL.Jm ε := (h w).2
    have hHξ : ∀ b, H *ᵥ ξ b = ξ b := by
      intro b
      simp only [ξ]
      rw [Matrix.mulVec_sum]
      exact Finset.sum_congr rfl fun c _ => by rw [Matrix.mulVec_smul, hHE]
    have hEHw : ∀ c d, hJ ε (rvc X w (X.eX c)) (H *ᵥ X.wfr u w d) = 0 := by
      intro c d
      rw [← hHE c, hJ_unitary ε hHU]
      exact ((X.wfr_perp u w d).1 c).1
    have hξHw : ∀ a d, hJ ε (ξ a) (H *ᵥ X.wfr u w d) = 0 := by
      intro a d
      simp only [ξ]
      rw [hJ_sum_left]
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [hJ_smul_left, hEHw c d, mul_zero]
    funext a b
    show hJ ε (X.wfr u' w a) (uMat ((t.pt.1⁻¹ * h * t.pt.1) w) *ᵥ X.wfr u' w b) = _
    rw [hm, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have e1 : hJ ε (X.wfr u' w a) (uMat (t.pt.1⁻¹ w) *ᵥ (H *ᵥ (uMat (t.pt.1 w) *ᵥ X.wfr u' w b))) =
        hJ ε (y a) (H *ᵥ y b) := by
      rw [← hJ_unitary ε hU (X.wfr u' w a), Matrix.mulVec_mulVec (H *ᵥ _) (uMat (t.pt.1 w)), hgg,
        Matrix.one_mulVec]
    rw [e1]
    have e2 : H *ᵥ y b = ξ b + ∑ d, A d b • (H *ᵥ X.wfr u w d) := by
      conv_lhs => rw [hdec b]
      rw [Matrix.mulVec_add, hHξ, Matrix.mulVec_sum]
      congr 1
      exact Finset.sum_congr rfl fun d _ => by rw [Matrix.mulVec_smul]
    rw [e2, hJ_add_right, hyξ, zero_add, hJ_sum_right]
    have e3 : ∀ d, hJ ε (y a) (A d b • (H *ᵥ X.wfr u w d)) =
        A d b * ∑ c, star (A c a) * hJ ε (X.wfr u w c) (H *ᵥ X.wfr u w d) := by
      intro d
      rw [hJ_smul_right]
      congr 1
      rw [hdec a, hJ_add_left, hξHw, zero_add, hJ_sum_left]
      simp_rw [hJ_smul_left]
    simp_rw [e3]
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.conjTranspose_apply]
    have hM : matW X.B.I (X.wfr u w) w h c d = hJ ε (X.wfr u w c) (H *ᵥ X.wfr u w d) := rfl
    rw [hM]
    ring
  · rw [Function.update_of_ne hw]
    have h1 : (t.pt.1⁻¹ * h * t.pt.1) w = 1 := by
      have : h w = 1 := hsupp w hw
      simp [this]
    have hmat : matW X.B.I (X.wfr u' w) w (t.pt.1⁻¹ * h * t.pt.1) = 1 := by
      funext a b
      show star (X.wfr u' w a) ⬝ᵥ (Formalism.REAL.Jm (X.B.I.ε w) *ᵥ (uMat ((t.pt.1⁻¹ * h * t.pt.1) w) *ᵥ X.wfr u' w b)) =
        (1 : Matrix (Fin D.R.k) (Fin D.R.k) ℂ) a b
      rw [h1]
      have e : uMat (1 : Formalism.REAL.UJ (X.B.I.ε w)) = 1 := rfl
      rw [e]
      exact Formalism.L2.SG.Pf.IdBlocks2.UkEmb.one_mat _ _ (fun a b => X.wfr_on u' w a b) a b
    rw [hmat, (X.piLoc_type u' w).2.2.1.1.1]
    rfl
end Formalism.L2.SG.Pf.IdBlocks2.Lift
