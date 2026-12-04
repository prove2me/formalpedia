-- Prove2me | solution 1 for Formalism.L2.S.S7.ZsCovMeas.isVolMeas_muV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:21:41.768203+00:00
-- url     : https://prove2.me/submissions/210b0ee3-2464-43e1-ac6a-6b21e95c4072

import Definitions.hex_63.hex_35.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_ZsCovFin
import Definitions.hex_19.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_ZsCovInf
import Definitions.hex_05.hex_aa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_VolumeClassRepresentatives_ZsCovMeas
import Theorems.hex_4b.hex_03.Thm_Formalism_L2_S_S7_ZsCovMeas_isHaar_muV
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
import Theorems.hex_bf.hex_1d.Thm_Formalism_IndefR_Eqv_P_isUnit_det
import Theorems.hex_1f.hex_e2.Thm_Formalism_IndefR_Eqv_eq_thetaC
import Theorems.hex_e6.hex_25.Thm_Formalism_IndefR_Eqv_ga_facts
import Theorems.hex_cb.hex_50.Thm_Formalism_IndefR_Eqv_isInfFam_thetaC
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_36.hex_c7.Thm_Formalism_L2_S_S7_ZsCovFin_finCond_brg
import Theorems.hex_4c.hex_75.Thm_Formalism_L2_S_S7_ZsCovInf_infCond
import Theorems.hex_84.hex_eb.Thm_Formalism_L2_S_S7_ZsCovInf_measAt
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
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
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta
open Formalism Formalism.L2 Formalism.L2.S Formalism.L2.S.S7 Formalism.L2.S.S7.ZsCovMeas
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} (fr : Formalism.IndefR.Eqv.UI.Frames D V)
namespace Formalism.L2.S.S7.ZsCovMeas
theorem _root_.solution (hcd : cdScaleTie D) (hΛ : fr.Λ = Formalism.IndefR.Eqv.UI.Lv D V) {P Q : ℕ}
    (e : ∀ v, Fin P ⊕ Fin Q ≃ Fin V.rank) (h1 : ∀ v i, fr.ε v (e v (Sum.inl i)) = true)
    (h2 : ∀ v j, fr.ε v (e v (Sum.inr j)) = false) (hc0 : ∀ v, D.s.cdScale V.rank (fr.ε v) ≠ 0)
    (μf : Measure (Formalism.IndefR.Eqv.UI.instV fr).Gf) [μf.IsHaarMeasure] [SigmaFinite μf]
    (hK : μf (Formalism.IndefR.Eqv.UI.instV fr).Kset = 1) :
    IsVolMeas D V P Q (muV fr μf) := by
  obtain ⟨k1, k2, k3, k4, k5⟩ := Formalism.IndefR.Eqv.ga_facts D V
  refine ⟨isHaar_muV fr hc0 μf, ?_⟩
  refine ⟨⟨Formalism.IndefR.Eqv.thetaC D, Formalism.IndefR.Eqv.isInfFam_thetaC D⟩, fun θ hθ => ?_⟩
  rw [Formalism.IndefR.Eqv.eq_thetaC D hθ]
  refine ⟨⟨fun ρ => ((fr.P (Formalism.L2.Host.tauPl D ρ))⁻¹).submatrix (e (Formalism.L2.Host.tauPl D ρ)) id, fun ρ => ?_⟩,
    fun A hA => ?_⟩
  · set v := Formalism.L2.Host.tauPl D ρ with hv
    have h := Formalism.IndefR.Eqv.MF.sq_gram (e v).symm (((fr.P v)⁻¹).submatrix (e v) id)
    rw [ZsCovInf.signs_eq (e v) (h1 v) (h2 v)] at h
    have hsub : (((fr.P v)⁻¹).submatrix (e v) id).submatrix (e v).symm id = (fr.P v)⁻¹ := by
      ext i j; simp
    rw [hsub] at h
    rw [← h]
    have h' := Formalism.IndefR.Eqv.MF.inv_frame (Formalism.IndefR.Eqv.P_isUnit_det fr v) (fr.spec v)
    rw [h']
    simp only [hv, Formalism.IndefR.Eqv.UI.phiV, Equiv.symm_apply_apply]
    rfl
  intro B hB
  set c : ∀ v, Formalism.REAL.UJ (fr.ε v) := fun v =>
    ZsCovInf.cEl fr v (hA ((Formalism.L2.Host.tauPl D).symm v)) (e v) (h1 v) (h2 v) with hcdef
  let S' : ∀ v : InfinitePlace D.host.F, Set (Formalism.REAL.UJ (fr.ε v)) := fun v =>
    (fun g : Formalism.REAL.UJ (fr.ε v) => c v * g * (c v)⁻¹) ⁻¹'
      (PI.UnitaryGroupMassFormula.CdHaarScale.Main.phi (e v) (h1 v) (h2 v) '' B ((Formalism.L2.Host.tauPl D).symm v))
  have hpre : (Formalism.IndefR.Eqv.UI.brg fr) ⁻¹' {h : GA D V | (∀ y, y ∈ latHat D.host.F D.host.E (L0c D V) ↔
        (finMat D.sp.cm.sig V.gram h).mulVec y ∈ latHat D.host.F D.host.E (L0c D V)) ∧
      ∀ ρ, ∃ b ∈ B ρ, UpqT.mat b * A ρ = A ρ * infMat D.sp.cm.sig V.gram (Formalism.IndefR.Eqv.thetaC D ρ) h} =
      ((Set.univ.pi S' : Set (∀ v : InfinitePlace D.host.F, Formalism.REAL.UJ (fr.ε v))) :
        Set (Formalism.IndefR.Eqv.UI.instV fr).Ginf) ×ˢ (Formalism.IndefR.Eqv.UI.instV fr).Kset := by
    ext x
    show (_ ∧ _) ↔ (_ ∧ _)
    refine (and_congr (ZsCovFin.finCond_brg fr hΛ x) Iff.rfl).trans (and_comm.trans (and_congr ?_ Iff.rfl))
    constructor
    · intro h v _
      exact (ZsCovInf.infCond fr v (hA ((Formalism.L2.Host.tauPl D).symm v)) (e v) (h1 v) (h2 v) x _).1
        (h ((Formalism.L2.Host.tauPl D).symm v))
    · intro h ρ
      have := (ZsCovInf.infCond fr (Formalism.L2.Host.tauPl D ρ) (hA ((Formalism.L2.Host.tauPl D).symm (Formalism.L2.Host.tauPl D ρ)))
        (e _) (h1 _) (h2 _) x _).2 (h (Formalism.L2.Host.tauPl D ρ) (Set.mem_univ _))
      rw [Equiv.symm_apply_apply] at this
      exact this
  have hmap := (Formalism.IndefR.Eqv.UI.brg fr).toHomeomorph.toMeasurableEquiv.map_apply
    (μ := (Formalism.IndefR.Eqv.UI.instV fr).muA μf) {h : GA D V | (∀ y, y ∈ latHat D.host.F D.host.E (L0c D V) ↔
        (finMat D.sp.cm.sig V.gram h).mulVec y ∈ latHat D.host.F D.host.E (L0c D V)) ∧
      ∀ ρ, ∃ b ∈ B ρ, UpqT.mat b * A ρ = A ρ * infMat D.sp.cm.sig V.gram (Formalism.IndefR.Eqv.thetaC D ρ) h}
  have hmeas : muV fr μf {h : GA D V | (∀ y, y ∈ latHat D.host.F D.host.E (L0c D V) ↔
        (finMat D.sp.cm.sig V.gram h).mulVec y ∈ latHat D.host.F D.host.E (L0c D V)) ∧
      ∀ ρ, ∃ b ∈ B ρ, UpqT.mat b * A ρ = A ρ * infMat D.sp.cm.sig V.gram (Formalism.IndefR.Eqv.thetaC D ρ) h} =
      cdProd fr * ((∏ v : InfinitePlace D.host.F, Formalism.REAL.muG (fr.ε v) (S' v)) *
        μf (Formalism.IndefR.Eqv.UI.instV fr).Kset) := by
    rw [muV, Measure.smul_apply, smul_eq_mul]
    congr 1
    refine (hmap.trans (congrArg _ hpre)).trans ?_
    exact (Measure.prod_prod _ _).trans (congrArg (· * μf (Formalism.IndefR.Eqv.UI.instV fr).Kset) (Measure.pi_pi _ _))
  rw [hmeas, hK, mul_one, cdProd, ← Finset.prod_mul_distrib]
  have hv : ∀ v, (D.s.cdScale V.rank (fr.ε v) : ENNReal) * Formalism.REAL.muG (fr.ε v) (S' v) =
      D.cd.cd P Q (B ((Formalism.L2.Host.tauPl D).symm v)) := fun v => by
    rw [← ZsCovInf.measAt hcd (e v) (h1 v) (h2 v) (c v) _ (hB _), Measure.smul_apply, smul_eq_mul]
  calc _ = ∏ v, D.cd.cd P Q (B ((Formalism.L2.Host.tauPl D).symm v)) := Finset.prod_congr rfl fun v _ => hv v
    _ = _ := Fintype.prod_equiv (Formalism.L2.Host.tauPl D).symm _ _ fun v => rfl
end Formalism.L2.S.S7.ZsCovMeas
