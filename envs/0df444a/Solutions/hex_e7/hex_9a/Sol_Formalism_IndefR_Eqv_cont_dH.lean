-- Prove2me | solution 1 for Formalism.IndefR.Eqv.cont_dH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T03:35:47.463053+00:00
-- url     : https://prove2.me/submissions/6ea2e21f-8381-489c-b0ca-93854c8a4be4

import Definitions.hex_5e.hex_c6.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ContReal
import Definitions.hex_da.hex_1e.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_SymplOHZeroRight
import Theorems.hex_2c.hex_37.Thm_Formalism_IndefR_Eqv_eFin_idem
import Theorems.hex_e4.hex_bd.Thm_Formalism_IndefR_Eqv_symplOH_zero_right
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_5b.hex_29.Thm_Formalism_IndefR_Eqv_Gf_fin
import Theorems.hex_01.hex_a6.Thm_Formalism_IndefR_Eqv_Gf_smooth
import Theorems.hex_25.hex_66.Thm_Formalism_IndefR_Eqv_cont_real
import Theorems.hex_b6.hex_5d.Thm_Formalism_IndefR_Eqv_continuous_symplOH_right
import Theorems.hex_74.hex_ea.Thm_Formalism_IndefR_Eqv_dH_smul_const
import Theorems.hex_82.hex_90.Thm_Formalism_IndefR_Eqv_eFin_smul_sub
import Theorems.hex_dc.hex_6f.Thm_Formalism_IndefR_Eqv_psi_real
import Theorems.hex_12.hex_bb.Thm_Formalism_IndefR_Eqv_symplOH_add_left
import Theorems.hex_55.hex_27.Thm_Formalism_IndefR_Eqv_symplOH_real_fin
import Theorems.hex_a2.hex_3f.Thm_Formalism_IndefR_Eqv_wo_fin_iff
import Theorems.hex_7e.hex_08.Thm_Formalism_IndefR_Eqv_wo_real_iff
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_6d.hex_e4.Thm_Formalism_L2_Col_ZSubHasBlocks_mono
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_38.hex_65.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_add
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory
  IsDedekindDomain NumberField Filter Topology
open scoped TensorProduct ContDiff
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {S T : HSp D} {k : ℕ} {ψ : AddChar (AF D.host.F) ℂ}
namespace Formalism.IndefR.Eqv
theorem _root_.solution (hψ : IsStdChar D ψ (-1)) {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f)
    {L : (Fin k → ℝ) →+ WO S T} (hL : IsRealFrame L) {P : WO S T →+ (Fin k → ℝ)} (hPc : Continuous P)
    (hLP : ∀ w, L (P w) = eInf D • w) {n : ℕ} (l : Fin n → Fin k) : Continuous (dH ψ L l f) := by
  obtain ⟨Λ, hΛ, hψΛ⟩ := psi_real ψ hψ
  have hψc : Continuous ψ := hψ.1.1
  obtain ⟨U, hUo, hUf⟩ := hf.level
  rw [continuous_iff_continuousAt]
  intro x0
  set R : (Fin k → ℝ) → ℂ := fun s => dH ψ L l f (x0 + L s)
  have hR : Continuous R := cont_real hΛ hψΛ hL hf x0 l
  set F : WO S T → ℂ := fun y => ψ (-(symplOH S T x0 (eFin D • y))) * R (P y)
  have hLPc : Continuous fun y => L (P y) := hL.1.comp hPc
  have hFc : Continuous F := by
    have he : (fun y : WO S T => eFin D • y) = fun y => y - L (P y) := funext fun y => by
      rw [hLP, eFin_smul_sub]
    have h1 : Continuous fun y : WO S T => symplOH S T x0 (eFin D • y) := by
      have h0 : Continuous fun y : WO S T => eFin D • y := by
        rw [he]; simp_rw [sub_eq_add_neg]; exact continuous_id.add hLPc.neg
      exact (continuous_symplOH_right x0).comp h0
    exact (hψc.comp (continuous_neg.comp h1)).mul (hR.comp hPc)
  have hO : ∀ᶠ y in 𝓝 (0 : WO S T), dH ψ L l f (x0 + y) = F y := by
    have hOo : IsOpen ((U : Set (WO S T)) ∩ (fun y => L (P y)) ⁻¹' U) := hUo.inter (hUo.preimage hLPc)
    have h0 : (0 : WO S T) ∈ (U : Set (WO S T)) ∩ (fun y => L (P y)) ⁻¹' U :=
      ⟨U.zero_mem, by show L (P 0) ∈ U; rw [map_zero, map_zero]; exact U.zero_mem⟩
    filter_upwards [hOo.mem_nhds h0] with y hy
    set u := y - L (P y)
    have huU : u ∈ U := U.sub_mem hy.1 hy.2
    have hue : u = eFin D • y := by simp only [u]; rw [hLP y]; exact eFin_smul_sub y
    have hufin : eFin D • u = u := by rw [hue, smul_smul, eFin_idem]
    have hfu : heisO ψ S T u f = f := hUf u huU ((wo_fin_iff u).mpr hufin)
    have hx : x0 + y = (x0 + L (P y)) + u := by simp only [u]; abel
    rw [hx, dH_smul_const l _ (Gf_fin hL u hufin hfu (x0 + L (P y))) (Gf_smooth hΛ hψΛ hL hf _)]
    have hr : eInf D • L (P y) = L (P y) := (wo_real_iff _).mp (hL.2.1 _)
    simp only [F, R]
    rw [symplOH_add_left, symplOH_real_fin (L (P y)) u hr hufin, add_zero, hue]
  have hF0 : F 0 = dH ψ L l f x0 := by
    simp only [F, R, smul_zero, map_zero, add_zero, symplOH_zero_right, neg_zero, AddChar.map_zero_eq_one, one_mul]
  have h1 : ContinuousAt (fun y => dH ψ L l f (x0 + y)) 0 :=
    (hFc.continuousAt).congr (hO.mono fun y hy => hy.symm)
  have h2 : ContinuousAt (fun x => x - x0) x0 := by
    simp_rw [sub_eq_add_neg]; exact (continuous_id.add continuous_const).continuousAt
  have h3 := ContinuousAt.comp_of_eq (g := fun y => dH ψ L l f (x0 + y)) h1 h2 (sub_self x0)
  refine h3.congr (Eventually.of_forall fun x => ?_)
  show dH ψ L l f (x0 + (x - x0)) = dH ψ L l f x
  rw [add_sub_cancel]
end Formalism.IndefR.Eqv
