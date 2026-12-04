-- Prove2me | solution 1 for PositivityTheory.CW.d2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T13:10:30.916038+00:00
-- url     : https://prove2.me/submissions/60b5a697-30e7-4256-a3fb-7f63dd0ac64b

import Definitions.hex_8d.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SmoothSeminormAndSobolevBounds
import Definitions.hex_d2.hex_45.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_PageTheorem
import Theorems.hex_ab.hex_8e.Thm_PositivityTheory_CW_PageTheorem_sob_add
import Theorems.hex_61.hex_a7.Thm_PositivityTheory_CW_PageTheorem_sob_smul
import Theorems.hex_16.hex_e8.Thm_PositivityTheory_CW_PageTheorem_sob_comm
import Theorems.hex_6c.hex_72.Thm_PositivityTheory_CW_PageTheorem_zero_of
import Theorems.hex_a2.hex_44.Thm_PositivityTheory_CW_PageTheorem_exists_lim
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_9e.hex_06.Thm_GlobalTheory_SmoothGlob_stdOp_apply
import Theorems.hex_6e.hex_ff.Thm_GlobalTheory_TypeSum_sm_iff
import Theorems.hex_70.hex_0e.Thm_GlobalTheory_TypeSum_sobNorm_nonneg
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
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.SmoothGlob.stdOp_apply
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
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.LowTypeDetermined Filter Topology
open PositivityTheory PositivityTheory.CW
open PageTheorem
namespace PositivityTheory.CW
theorem _root_.solution : D2 := by
  classical
  intro n ε H _ _ _ σ hU hI E _ _ _ _ _ _ p π dπ hπ hD T₀ hT₀
  have hp := hπ.withSeminorms
  have hT₀' : ∀ i, ∃ (S : List (List (Mx n))) (C : ℝ), Words (lieSet ε) S ∧
      ∀ w, IsKFin ε σ w → p i (T₀ w) ≤ C * sobNorm σ S w := hT₀
  choose S C hS hC using hT₀'
  have hsm : ∀ v, IsKFin ε σ v → Sm ε σ v := hD.1
  have hsub : ∀ a b : H, Sm ε σ a → Sm ε σ b → Sm ε σ (a - b) := fun a b ha hb =>
    sm_iff.2 ((smooth (Jm ε) σ).sub_mem (sm_iff.1 ha) (sm_iff.1 hb))
  have hC' : ∀ i v, IsKFin ε σ v → p i (T₀ v) ≤ |C i| * sobNorm σ (S i) v := fun i v hv =>
    (hC i v hv).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sobNorm_nonneg _ _ _))
  choose! F hF using exists_lim hU hp hD T₀ S C hS hC
  have hadd : ∀ a b : H, Sm ε σ a → Sm ε σ b → F (a + b) = F a + F b := by
    intro a b ha hb
    have hab : Sm ε σ (a + b) := sm_iff.2 ((smooth (Jm ε) σ).add_mem (sm_iff.1 ha) (sm_iff.1 hb))
    rw [← sub_eq_zero]
    refine zero_of hp _ fun i δ hδ => ?_
    have hη0 : 0 < δ / (4 * (|C i| + 1)) := by positivity
    obtain ⟨va, hva, hva'⟩ := hD.2.2 a ha (S i) (hS i) _ hη0
    obtain ⟨vb, hvb, hvb'⟩ := hD.2.2 b hb (S i) (hS i) _ hη0
    have h1 := hF (a + b) hab i (va + vb) ((kfin ε σ).add_mem hva hvb)
    have h2 := hF a ha i va hva
    have h3 := hF b hb i vb hvb
    have h4 : sobNorm σ (S i) (a + b - (va + vb)) ≤ sobNorm σ (S i) (a - va) + sobNorm σ (S i) (b - vb) := by
      have e : a + b - (va + vb) = (a - va) + (b - vb) := by abel
      rw [e]
      exact sob_add hU (S i) (hS i) (hsub _ _ ha (hsm _ hva)) (hsub _ _ hb (hsm _ hvb))
    have e5 : F (a + b) - (F a + F b) = (F (a + b) - T₀ (va + vb)) - (F a - T₀ va) - (F b - T₀ vb) := by
      rw [map_add]; abel
    have h6 : p i (F (a + b) - (F a + F b)) ≤
        p i (F (a + b) - T₀ (va + vb)) + p i (F a - T₀ va) + p i (F b - T₀ vb) := by
      rw [e5]
      refine (map_sub_le_add _ _ _).trans ?_
      have := map_sub_le_add (p i) (F (a + b) - T₀ (va + vb)) (F a - T₀ va)
      linarith
    have hA := abs_nonneg (C i)
    have m1 := mul_le_mul_of_nonneg_left h4 hA
    have m2 := mul_le_mul_of_nonneg_left hva'.le hA
    have m3 := mul_le_mul_of_nonneg_left hvb'.le hA
    have hηd : 4 * ((|C i| + 1) * (δ / (4 * (|C i| + 1)))) = δ := by field_simp
    nlinarith
  have hsmul : ∀ (c : ℂ) (a : H), Sm ε σ a → F (c • a) = c • F a := by
    intro c a ha
    have hca : Sm ε σ (c • a) := sm_iff.2 ((smooth (Jm ε) σ).smul_mem c (sm_iff.1 ha))
    rw [← sub_eq_zero]
    refine zero_of hp _ fun i δ hδ => ?_
    have hη0 : 0 < δ / (2 * ((|C i| + 1) * (‖c‖ + 1))) := by positivity
    obtain ⟨v, hv, hv'⟩ := hD.2.2 a ha (S i) (hS i) _ hη0
    have h1 := hF (c • a) hca i (c • v) ((kfin ε σ).smul_mem c hv)
    have h2 := hF a ha i v hv
    have e : c • a - c • v = c • (a - v) := (smul_sub c a v).symm
    rw [e, sob_smul hU (S i) (hS i) c (hsub _ _ ha (hsm _ hv))] at h1
    have e5 : F (c • a) - c • F a = (F (c • a) - T₀ (c • v)) - c • (F a - T₀ v) := by
      rw [map_smul, smul_sub]; abel
    have h6 : p i (F (c • a) - c • F a) ≤ p i (F (c • a) - T₀ (c • v)) + ‖c‖ * p i (F a - T₀ v) := by
      rw [e5, ← map_smul_eq_mul]
      exact map_sub_le_add _ _ _
    have hA := abs_nonneg (C i)
    have hc0 := norm_nonneg c
    have s0 := sobNorm_nonneg σ (S i) (a - v)
    have m1 := mul_le_mul_of_nonneg_left h2 hc0
    have m2 : |C i| * ‖c‖ * sobNorm σ (S i) (a - v) ≤ |C i| * ‖c‖ * (δ / (2 * ((|C i| + 1) * (‖c‖ + 1)))) :=
      mul_le_mul_of_nonneg_left hv'.le (by positivity)
    have m3 : |C i| * ‖c‖ * (δ / (2 * ((|C i| + 1) * (‖c‖ + 1)))) ≤
        (|C i| + 1) * (‖c‖ + 1) * (δ / (2 * ((|C i| + 1) * (‖c‖ + 1)))) :=
      mul_le_mul_of_nonneg_right (by nlinarith) hη0.le
    have hηd : 2 * ((|C i| + 1) * (‖c‖ + 1) * (δ / (2 * ((|C i| + 1) * (‖c‖ + 1))))) = δ := by field_simp
    nlinarith
  let f : smooth (Jm ε) σ →ₗ[ℂ] E :=
    { toFun := fun w => F w
      map_add' := fun a b => hadd a b a.2 b.2
      map_smul' := fun c a => hsmul c a a.2 }
  obtain ⟨T, hT⟩ := LinearMap.exists_extend f
  have e : ∀ w, Sm ε σ w → T w = F w := fun w hw => LinearMap.congr_fun hT ⟨w, sm_iff.1 hw⟩
  refine ⟨T, fun v hv => ?_, fun i => ⟨S i, |C i|, hS i, fun w hw => ?_⟩⟩
  · rw [e v (hsm v hv), ← sub_eq_zero]
    refine zero_of hp _ fun i δ hδ => ?_
    have h0 : sobNorm σ (S i) (v - v) = 0 := by
      rw [show v - v = (0 : ℂ) • v by simp, sob_smul hU (S i) (hS i) 0 (hsm v hv)]
      simp
    have := hF v (hsm v hv) i v hv
    rw [h0, mul_zero] at this
    linarith
  · rw [e w hw]
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have hη0 : 0 < δ / (2 * (|C i| + 1)) := by positivity
    obtain ⟨v, hv, hv'⟩ := hD.2.2 w hw (S i) (hS i) _ hη0
    have h1 := hF w hw i v hv
    have h2 := hC' i v hv
    have h3 : sobNorm σ (S i) v ≤ sobNorm σ (S i) w + sobNorm σ (S i) (w - v) := by
      have := sob_add hU (S i) (hS i) hw (hsub _ _ (hsm v hv) hw)
      rw [add_sub_cancel] at this
      rwa [sob_comm hU (S i) (hS i) (hsm v hv) hw] at this
    have h4 : p i (F w) ≤ p i (F w - T₀ v) + p i (T₀ v) := by
      have := map_add_le_add (p i) (F w - T₀ v) (T₀ v)
      rwa [sub_add_cancel] at this
    have hA := abs_nonneg (C i)
    have s0 := sobNorm_nonneg σ (S i) (w - v)
    have m1 := mul_le_mul_of_nonneg_left h3 hA
    have m2 := mul_le_mul_of_nonneg_left hv'.le hA
    have hηd : 2 * ((|C i| + 1) * (δ / (2 * (|C i| + 1)))) = δ := by field_simp
    nlinarith
end PositivityTheory.CW
