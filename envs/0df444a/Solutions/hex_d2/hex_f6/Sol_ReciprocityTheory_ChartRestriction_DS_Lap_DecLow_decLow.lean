-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.DecLow.decLow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:58:59.001506+00:00
-- url     : https://prove2.me/submissions/763d3856-f738-4a96-8f0f-f934a9dd87f4

import Definitions.hex_4c.hex_d3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RangeDatumEmbedding
import Definitions.hex_eb.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SigZeroTop
import Definitions.hex_87.hex_6c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_PsiFor
import Definitions.hex_b4.hex_7f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_DecDeriv
import Definitions.hex_12.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_TransportInt
import Definitions.hex_68.hex_d4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_CayleyIndep
import Definitions.hex_a1.hex_bb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_BesselVectors_DecLow
import Theorems.hex_78.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_DecLow_frob_conj_eq
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_2b.hex_9f.Thm_ReciprocityTheory_ChartRestriction_DS_HW_kType_exists
import Theorems.hex_8e.hex_da.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_DecDeriv_psiM_frob_dec
import Theorems.hex_d6.hex_02.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TransportInt_cayley_signature
import Theorems.hex_78.hex_83.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_cayleyIndep
import Theorems.hex_11.hex_d8.Thm_ReciprocityTheory_ChartRestriction_DS_S7_isPsiFor_psiM
import Theorems.hex_01.hex_c4.Thm_ReciprocityTheory_ChartRestriction_DS_anyF
import Theorems.hex_48.hex_f8.Thm_ReciprocityTheory_ChartRestriction_DS_mir_isHCParam_iff
import Theorems.hex_b8.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_prFst_apply
import Theorems.hex_93.hex_2f.Thm_ReciprocityTheory_ChartRestriction_DS_prSnd_apply
import Theorems.hex_d0.hex_88.Thm_ReciprocityTheory_ChartRestriction_DS_szt_conj_mem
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
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.prFst_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.prSnd_apply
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
open Matrix
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.DecLow
namespace ReciprocityTheory.ChartRestriction.DS.Lap.DecLow
theorem _root_.solution (k r : ℕ) (hk : 1 ≤ k) (ε : Fin (2 * r + k + 1) → Bool) (lam : Fin (2 * r + k + 1) → ℝ) (h : ℝ)
    (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (σ : Mat k r → (H →L[ℂ] H))
    (hlamR : Formalism.QuantumDeterminants.IsHCParam lam) (hDS : Formalism.MainNotions.S.IsDSHpk k r ε lam σ)
    (hgapAt : Formalism.QuantumDeterminants.GapAtLeast ε lam h) (hh : 120 * ((2 * r + k + 1 : ℕ) : ℝ) ^ 3 ≤ h)
    (P : Mat k r) (hP : Formalism.MainNotions.S.IsCayleyU k r ε P) (w₁ w₂ : H)
    (h₁ : w₁ ∈ Formalism.MainNotions.S.lowKSub ε lam (fun g => σ (P⁻¹ * g * P)))
    (h₂ : w₂ ∈ Formalism.MainNotions.S.lowKSub ε lam (fun g => σ (P⁻¹ * g * P))) :
    ∃ C : ℝ, ∀ x ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r),
      ‖⟪w₂, σ x w₁⟫_ℂ‖ ≤ C * Formalism.FourierDecayAlt.B.gN x ^ (-(h / (8 * Real.sqrt (2 * ((r : ℝ) + 1))))) := by
  obtain ⟨P₀, hP₀, hds₀⟩ := hDS
  have hds := (cayleyIndep k r ε lam H σ P₀ P hP₀ hP hds₀).1
  obtain ⟨hp, hq⟩ := TransportInt.cayley_signature hP.1
  have hlam : S7.IsHCParam lam := (mir_isHCParam_iff lam).1 hlamR
  have hq0 : S7.q0 ε = r + 1 := by unfold S7.q0; rw [hp, hq]; omega
  have hq1 : 1 ≤ S7.q0 ε := by omega
  set N : ℝ := ((2 * r + k + 1 : ℕ) : ℝ) with hN
  have hN1 : (1 : ℝ) ≤ N := by rw [hN]; exact_mod_cast (by omega : 1 ≤ 2 * r + k + 1)
  have hpN : (pOf ε : ℝ) ≤ N := by rw [hN, hp]; exact_mod_cast (by omega : k + r ≤ 2 * r + k + 1)
  have hqN : (qOf ε : ℝ) ≤ N := by rw [hN, hq]; exact_mod_cast (by omega : r + 1 ≤ 2 * r + k + 1)
  have hq0N : (S7.q0 ε : ℝ) ≤ N := by rw [hN, hq0]; exact_mod_cast (by omega : r + 1 ≤ 2 * r + k + 1)
  have hN3 : (1 : ℝ) ≤ N ^ 3 := one_le_pow₀ hN1
  have hpq : N * (pOf ε : ℝ) * (qOf ε : ℝ) ≤ N ^ 3 := by
    calc N * (pOf ε : ℝ) * (qOf ε : ℝ) ≤ N * N * N := by gcongr
      _ = N ^ 3 := by ring
  have hnq : N * (S7.q0 ε : ℝ) ≤ N ^ 3 := by
    calc N * (S7.q0 ε : ℝ) ≤ N * N := by gcongr
      _ = N * N * 1 := by ring
      _ ≤ N * N * N := by gcongr
      _ = N ^ 3 := by ring
  have hgap : StdGap ε lam := ⟨hlam.1, h, hgapAt, by linarith⟩
  have h8 : 8 * N * (S7.q0 ε : ℝ) < h := by linarith
  have h0 : 0 < h := by linarith
  choose mm hmm using hlam.2
  let μ : Fin (2 * r + k + 1) → ℤ := fun a => mm a + ((2 * r + k + 1 : ℕ) : ℤ) - 1 - ((a : ℕ) : ℤ)
  have hμ : S7.IsMu lam μ := by
    unfold S7.IsMu
    intro a
    have ha := hmm a
    simp only [μ]
    unfold rho
    push_cast at ha ⊢
    linarith
  obtain ⟨T⟩ := HW.kType_exists ε lam hlam
  have hΨ := (S7.isPsiFor_psiM ε lam h T μ hlam hμ hgapAt hq1 h8).1
  obtain ⟨j, -, -, hran, hF⟩ := anyF hds hgap hΨ
  obtain ⟨C, hC⟩ := S0.DecDeriv.psiM_frob_dec ε lam h T μ hlam hgapAt h0 hq1 hμ
  rw [← hran] at h₁ h₂
  obtain ⟨v₁, rfl⟩ := h₁
  obtain ⟨v₂, rfl⟩ := h₂
  refine ⟨‖v₂‖ * ‖v₁‖ * C, fun x hx => ?_⟩
  have hg := szt_conj_mem hP hx
  have hd : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP.1.1
  have hback : P⁻¹ * (P * x * P⁻¹) * P = x := by
    have e : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hd
    calc P⁻¹ * (P * x * P⁻¹) * P = (P⁻¹ * P) * x * (P⁻¹ * P) := by simp only [Matrix.mul_assoc]
      _ = x := by rw [e, Matrix.one_mul, Matrix.mul_one]
  have hco : ⟪j v₂, σ x (j v₁)⟫_ℂ = ⟪v₂, S7.PsiM T μ (P * x * P⁻¹) v₁⟫_ℂ := by
    rw [← hF _ hg, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.comp_apply, hback]
  have hb := hC _ hg
  rw [frob_conj_eq hP, hq0] at hb
  push_cast at hb
  calc ‖⟪(j : T.V →ₗ[ℂ] H) v₂, σ x ((j : T.V →ₗ[ℂ] H) v₁)⟫_ℂ‖
      = ‖⟪v₂, S7.PsiM T μ (P * x * P⁻¹) v₁⟫_ℂ‖ := congrArg norm hco
    _ ≤ ‖v₂‖ * ‖S7.PsiM T μ (P * x * P⁻¹) v₁‖ := norm_inner_le_norm _ _
    _ ≤ ‖v₂‖ * (‖S7.PsiM T μ (P * x * P⁻¹)‖ * ‖v₁‖) := by
        gcongr
        exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖v₂‖ * (C * Formalism.FourierDecayAlt.B.gN x ^ (-(h / (8 * Real.sqrt (2 * ((r : ℝ) + 1))))) * ‖v₁‖) := by gcongr
    _ = _ := by ring
end ReciprocityTheory.ChartRestriction.DS.Lap.DecLow
