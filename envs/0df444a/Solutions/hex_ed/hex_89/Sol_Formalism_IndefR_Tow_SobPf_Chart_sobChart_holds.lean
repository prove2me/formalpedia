-- Prove2me | solution 1 for Formalism.IndefR.Tow.SobPf.Chart.sobChart_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:19:25.741719+00:00
-- url     : https://prove2.me/submissions/fbd0b7ca-2842-405e-bb5e-d886a803c78b

import Definitions.hex_c0.hex_61.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_HasStrictFDerivAtOneProd
import Definitions.hex_ce.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfChart
import Theorems.hex_f3.hex_db.Thm_Formalism_IndefR_Tow_SobPf_Chart_norm_le_sum
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_fa.hex_f9.Thm_Formalism_IndefR_Tow_OrbStPf_pds_cons
import Theorems.hex_e3.hex_7d.Thm_Formalism_IndefR_Tow_OrbStPf_pds_nil
import Theorems.hex_76.hex_8e.Thm_Formalism_IndefR_Tow_SobPf_Chart_cay_inj
import Theorems.hex_1f.hex_88.Thm_Formalism_IndefR_Tow_SobPf_Chart_cay_mem
import Theorems.hex_da.hex_5b.Thm_Formalism_IndefR_Tow_SobPf_Chart_hasStrictFDerivAt_cay
import Theorems.hex_60.hex_b2.Thm_Formalism_IndefR_Tow_SobPf_Chart_hasStrictFDerivAt_oneProd
import Theorems.hex_57.hex_37.Thm_Formalism_IndefR_Tow_SobPf_Chart_isUnit_two
import Theorems.hex_31.hex_94.Thm_Formalism_IndefR_Tow_SobPf_Chart_lin_apply
import Theorems.hex_56.hex_ef.Thm_Formalism_IndefR_Tow_SobPf_Chart_oneProd_mem
import Theorems.hex_5b.hex_22.Thm_Formalism_IndefR_Tow_SobPf_Chart_oneProd_zero
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.IndefR.Tow.OrbStPf.pds_cons
attribute [local simp] Formalism.IndefR.Tow.OrbStPf.pds_nil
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
open Matrix Filter Topology
open scoped NNReal
open Formalism Formalism.IndefR Formalism.IndefR.Tow Formalism.IndefR.Tow.SobPf
open Formalism.IndefR.Tow.SobPf.Chart
attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ}
namespace Formalism.IndefR.Tow.SobPf.Chart
theorem _root_.solution : SobChart := by
  intro n G s _
  classical
  let L := lieSub G
  let d := Module.finrank ℝ L
  let b := Module.finBasis ℝ L
  let Y : Fin d → Matrix (Fin n) (Fin n) ℂ := fun i => (b i : Matrix (Fin n) (Fin n) ℂ)
  have hY : ∀ i, Y i ∈ lieG G := fun i => (b i).2
  refine ⟨d, Y, hY, ?_⟩
  let ψ : (Fin d → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ := L.subtype ∘ₗ b.equivFun.symm.toLinearMap
  have hψ : ∀ t, ψ t = lin Y t := by
    intro t
    simp [ψ, lin_apply, Y, Module.Basis.equivFun_symm_apply]
    try rfl
  have hinj : LinearMap.ker ψ = ⊥ := by
    rw [LinearMap.ker_eq_bot]
    exact Subtype.val_injective.comp b.equivFun.symm.injective
  obtain ⟨Q0, hQ0⟩ := ψ.exists_leftInverse_of_injective hinj
  let Q : Matrix (Fin n) (Fin n) ℂ →L[ℝ] (Fin d → ℝ) := LinearMap.toContinuousLinearMap Q0
  have hQψ : ∀ t, Q (ψ t) = t := fun t => LinearMap.congr_fun hQ0 t
  have hback : ∀ X ∈ lieG G, ψ (Q X) = X := by
    intro X hX
    have e : X = ψ (b.equivFun ⟨X, hX⟩) := by simp [ψ]
    rw [e, hQψ]
  let f : (Fin d → ℝ) → (Fin d → ℝ) := fun t => Q (cay (oneProd Y t))
  have hcay : HasStrictFDerivAt (cay : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ)
      (1 : Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ) (oneProd Y 0) := by
    rw [oneProd_zero]; exact hasStrictFDerivAt_cay
  have hΦ := hcay.comp (0 : Fin d → ℝ) (hasStrictFDerivAt_oneProd Y)
  have hf := Q.hasStrictFDerivAt.comp (0 : Fin d → ℝ) hΦ
  have hf' : HasStrictFDerivAt f
      ((ContinuousLinearEquiv.refl ℝ (Fin d → ℝ) : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))) 0 := by
    refine hf.congr_fderiv ?_
    ext1 t
    change Q (lin Y t) = t
    rw [← hψ]
    exact hQψ t
  have hmap := hf'.map_nhds_eq_of_equiv
  have hcay1 : cay (1 : Matrix (Fin n) (Fin n) ℂ) = 0 := by simp [cay]
  have hf0 : f 0 = 0 := by
    show Q (cay (oneProd Y 0)) = 0
    rw [oneProd_zero, hcay1, map_zero]
  rw [hf0] at hmap
  intro ε hε
  have hcont : ContinuousAt (oneProd Y) 0 := (hasStrictFDerivAt_oneProd Y).continuousAt
  have hUnit : {t : Fin d → ℝ | IsUnit (oneProd Y t + 1)} ∈ 𝓝 (0 : Fin d → ℝ) := by
    have hc : ContinuousAt (fun t => oneProd Y t + 1) 0 := hcont.add continuousAt_const
    have h2 : IsUnit (oneProd Y 0 + 1) := by rw [oneProd_zero]; exact isUnit_two
    exact hc.preimage_mem_nhds (Units.isOpen.mem_nhds h2)
  have hB : Metric.ball (0 : Fin d → ℝ) ε ∩ {t | IsUnit (oneProd Y t + 1)} ∈ 𝓝 (0 : Fin d → ℝ) :=
    Filter.inter_mem (Metric.ball_mem_nhds 0 hε) hUnit
  have hfB : f '' (Metric.ball (0 : Fin d → ℝ) ε ∩ {t | IsUnit (oneProd Y t + 1)}) ∈ 𝓝 (0 : Fin d → ℝ) := by
    rw [← hmap]; exact Filter.image_mem_map hB
  have hk : ContinuousAt (fun g => Q (cay g)) (1 : Matrix (Fin n) (Fin n) ℂ) :=
    Q.continuous.continuousAt.comp hasStrictFDerivAt_cay.continuousAt
  have hN : {g : Matrix (Fin n) (Fin n) ℂ | Q (cay g) ∈
      f '' (Metric.ball (0 : Fin d → ℝ) ε ∩ {t | IsUnit (oneProd Y t + 1)})} ∩ {g | IsUnit (g + 1)} ∈
      𝓝 (1 : Matrix (Fin n) (Fin n) ℂ) := by
    refine Filter.inter_mem ?_ ?_
    · refine hk.preimage_mem_nhds ?_
      show _ ∈ 𝓝 (Q (cay 1))
      rw [hcay1, map_zero]
      exact hfB
    · have hc : ContinuousAt (fun g : Matrix (Fin n) (Fin n) ℂ => g + 1) 1 :=
        continuousAt_id.add continuousAt_const
      exact hc.preimage_mem_nhds (Units.isOpen.mem_nhds isUnit_two)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hN
  have hδ : 0 < r / ((n : ℝ) * n + 1) := by positivity
  refine ⟨r / ((n : ℝ) * n + 1), hδ, ?_⟩
  intro g hg hgd
  have hnorm : ‖g - 1‖ < r := by
    calc ‖g - 1‖ ≤ ∑ i, ∑ j, ‖(g - 1) i j‖ := norm_le_sum _
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, r / ((n : ℝ) * n + 1) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [Matrix.sub_apply]; exact (hgd i j).le
      _ = (n : ℝ) * n * (r / ((n : ℝ) * n + 1)) := by simp [Finset.sum_const, mul_assoc]
      _ < r := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  have hgN := hball (by rw [Metric.mem_ball, dist_eq_norm]; exact hnorm)
  obtain ⟨⟨t, ⟨htB, htU⟩, hft⟩, hgU⟩ := hgN
  refine ⟨t, fun i => ?_, ?_⟩
  · have h1 := norm_le_pi_norm t i
    have h2 := mem_ball_zero_iff.1 htB
    rw [Real.norm_eq_abs] at h1
    linarith
  · have e1 : cay (oneProd Y t) = cay g := calc
      cay (oneProd Y t) = ψ (Q (cay (oneProd Y t))) :=
          (hback _ (cay_mem G _ (oneProd_mem G Y hY t) htU)).symm
      _ = ψ (Q (cay g)) := congrArg ψ hft
      _ = cay g := hback _ (cay_mem G g hg hgU)
    exact (cay_inj htU hgU e1).symm
end Formalism.IndefR.Tow.SobPf.Chart
