-- Prove2me | solution 1 for Formalism.IndefR.Eqv.fatou_om
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:29:24.562591+00:00
-- url     : https://prove2.me/submissions/45994772-99c8-4737-9e63-8f761b26f220

import Definitions.hex_e2.hex_3c.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_ShiftedBound
import Definitions.hex_1b.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_FatouOm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_01.hex_a6.Thm_Formalism_IndefR_Eqv_Gf_smooth
import Theorems.hex_c6.hex_19.Thm_Formalism_IndefR_Eqv_md_bound
import Theorems.hex_fe.hex_11.Thm_Formalism_IndefR_Eqv_md_tendsto_seq
import Theorems.hex_ed.hex_0f.Thm_Formalism_IndefR_Eqv_md_theta
import Theorems.hex_21.hex_fa.Thm_Formalism_IndefR_Eqv_norm_ev
import Theorems.hex_08.hex_cc.Thm_Formalism_IndefR_Eqv_om_md
import Theorems.hex_dc.hex_6f.Thm_Formalism_IndefR_Eqv_psi_real
import Theorems.hex_01.hex_7c.Thm_Formalism_IndefR_Eqv_shifted_bound
import Theorems.hex_85.hex_50.Thm_Formalism_IndefR_Eqv_transported_frame
import Theorems.hex_81.hex_dd.Thm_Formalism_IndefR_PHeisFC_finCovol
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open scoped TensorProduct ContDiff ENNReal
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {S T : HSp D} {k : ℕ}
namespace Formalism.IndefR.Eqv
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} {χS χT : (AE D)ˣ →* Circle}
    {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)} (hω : IsWeilDatumO ψ S T χS χT om)
    {f : WO S T → ℂ} (hf : IsThetaFunO ψ S T f) {L : (Fin k → ℝ) →+ WO S T} {P : WO S T →+ (Fin k → ℝ)}
    (hL : IsRealFrame L) (hPc : Continuous P) (hLP : ∀ w, L (P w) = eInf D • w) (g : GA D S) (h : GA D T)
    {μ : Measure (WO S T)} {𝓕 : Set (WO S T)} (hμ : μ.IsAddHaarMeasure)
    (h𝓕 : IsAddFundamentalDomain (ratL T S) 𝓕 μ) {n : ℕ} (l : Fin n → Fin k) :
    ∫⁻ x in 𝓕, ‖dH ψ L l (om (g, h) f) x‖ₑ ^ 2 ∂μ ≤
      ∫⁻ x in 𝓕, ‖dH ψ ((actOAdd g⁻¹ h⁻¹).comp L) l f x‖ₑ ^ 2 ∂μ := by
  have hψ := hω.std
  obtain ⟨Λ, hΛ, hψΛ⟩ := psi_real ψ hψ
  obtain ⟨hM, hPMc, hMP⟩ := transported_frame hL hPc hLP g h
  set M := (actOAdd g⁻¹ h⁻¹).comp L
  set v : Fin n → (Fin k → ℝ) := fun i => ev (l i)
  set hj : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
  have hjpos : ∀ j, 0 < hj j := fun j => by positivity
  have hjle : ∀ j, hj j ≤ 1 := fun j => by
    simp only [hj]; rw [div_le_one (by positivity)]; linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
  set Tf : ℕ → WO S T → ℂ := fun j y => md (Gf ψ M f y) n v (hj j) 0
  have hT : ∀ j, IsThetaFunO ψ S T (Tf j) := fun j => md_theta hψ hf hM n v (hj j) 0
  have hom : ∀ j, om (g, h) (Tf j) = fun x => md (Gf ψ L (om (g, h) f) x) n v (hj j) 0 := fun j =>
    om_md hω hf L hL g h n v (hj j) 0
  have hf' : IsThetaFunO ψ S T (om (g, h) f) := hω.om_pres (g, h) f hf
  have hlimL : ∀ x, Tendsto (fun j => om (g, h) (Tf j) x) atTop (𝓝 (dH ψ L l (om (g, h) f) x)) := by
    intro x
    have e : (fun j => om (g, h) (Tf j) x) = fun j => md (Gf ψ L (om (g, h) f) x) n v (hj j) 0 :=
      funext fun j => congrFun (hom j) x
    rw [e]
    exact md_tendsto_seq (Gf_smooth hΛ hψΛ hL hf' x) v
  have hlimM : ∀ y, Tendsto (fun j => Tf j y) atTop (𝓝 (dH ψ M l f y)) := fun y =>
    md_tendsto_seq (Gf_smooth hΛ hψΛ hM hf y) v
  obtain ⟨B, hB⟩ := shifted_bound hψ hf hM hPMc hMP n (n : ℝ) (Nat.cast_nonneg n)
  have hTb : ∀ j y, ‖Tf j y‖ ≤ B := by
    intro j y
    have := md_bound n (Gf ψ M f y) (Gf_smooth hΛ hψΛ hM hf y) v (hj j) (hjpos j) 0 B (fun t ht => hB y t (by
      have hsum : ∑ i, ‖v i‖ = n := by simp [v, norm_ev]
      rw [sub_zero, hsum] at ht
      calc ‖t‖ ≤ hj j * n := ht
        _ ≤ 1 * n := mul_le_mul_of_nonneg_right (hjle j) (Nat.cast_nonneg n)
        _ = n := one_mul _))
    simpa [v, norm_ev] using this

  have hF : ∀ x, Tendsto (fun j => ‖om (g, h) (Tf j) x‖ₑ ^ 2) atTop (𝓝 (‖dH ψ L l (om (g, h) f) x‖ₑ ^ 2)) :=
    fun x => ((ENNReal.continuous_pow 2).comp continuous_enorm).continuousAt.tendsto.comp (hlimL x)
  have hmeas : ∀ j, Measurable fun x => ‖om (g, h) (Tf j) x‖ₑ ^ 2 := fun j =>
    (hω.om_pres (g, h) _ (hT j)).cont.enorm.measurable.pow_const 2
  have step1 : ∫⁻ x in 𝓕, ‖dH ψ L l (om (g, h) f) x‖ₑ ^ 2 ∂μ ≤
      liminf (fun j => ∫⁻ x in 𝓕, ‖om (g, h) (Tf j) x‖ₑ ^ 2 ∂μ) atTop := by
    calc ∫⁻ x in 𝓕, ‖dH ψ L l (om (g, h) f) x‖ₑ ^ 2 ∂μ
        = ∫⁻ x in 𝓕, liminf (fun j => ‖om (g, h) (Tf j) x‖ₑ ^ 2) atTop ∂μ :=
          lintegral_congr fun x => ((hF x).liminf_eq).symm
      _ ≤ _ := lintegral_liminf_le (u := atTop) (f := fun j x => ‖om (g, h) (Tf j) x‖ₑ ^ 2) hmeas
  have step2 : ∀ j, ∫⁻ x in 𝓕, ‖om (g, h) (Tf j) x‖ₑ ^ 2 ∂μ = ∫⁻ x in 𝓕, ‖Tf j x‖ₑ ^ 2 ∂μ := fun j =>
    hω.om_unit μ 𝓕 hμ h𝓕 (g, h) (Tf j) (hT j)
  have hfin : μ 𝓕 < ⊤ := (PHeisFC.finCovol T S).2 μ 𝓕 hμ h𝓕
  have step3 : Tendsto (fun j => ∫⁻ x in 𝓕, ‖Tf j x‖ₑ ^ 2 ∂μ) atTop (𝓝 (∫⁻ x in 𝓕, ‖dH ψ M l f x‖ₑ ^ 2 ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ => ‖(B : ℂ)‖ₑ ^ 2)
      (fun j => (hT j).cont.enorm.measurable.pow_const 2) (fun j => Eventually.of_forall fun y => ?_) ?_
      (Eventually.of_forall fun y => ((ENNReal.continuous_pow 2).comp continuous_enorm).continuousAt.tendsto.comp
        (hlimM y))
    · show ‖Tf j y‖ₑ ^ 2 ≤ ‖(B : ℂ)‖ₑ ^ 2
      gcongr
      rw [← ofReal_norm, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ((hTb j y).trans (by rw [Complex.norm_real]; exact le_abs_self B))
    · rw [setLIntegral_const]
      exact ENNReal.mul_ne_top (ENNReal.pow_ne_top enorm_ne_top) hfin.ne
  calc ∫⁻ x in 𝓕, ‖dH ψ L l (om (g, h) f) x‖ₑ ^ 2 ∂μ
      ≤ liminf (fun j => ∫⁻ x in 𝓕, ‖om (g, h) (Tf j) x‖ₑ ^ 2 ∂μ) atTop := step1
    _ = liminf (fun j => ∫⁻ x in 𝓕, ‖Tf j x‖ₑ ^ 2 ∂μ) atTop := by simp_rw [step2]
    _ = _ := step3.liminf_eq
end Formalism.IndefR.Eqv
