-- Prove2me | solution 1 for GlobalTheory.UnfoldLaw.sum_reps_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T15:54:07.125563+00:00
-- url     : https://prove2.me/submissions/5e6124d5-f18e-4532-9ef3-7ff977d60ca7

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_14.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnipotentCharacterArgumentMulStabilizer
import Definitions.hex_78.hex_32.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnipotentRadicalsActAffineUnfoldingSpaces
import Definitions.hex_57.hex_11.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnfoldingCharacterArgumentCompUnipotentRadicals
import Definitions.hex_e7.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnfoldingAffineSpaceMemIffIntrinsic
import Definitions.hex_2b.hex_99.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_BoxSumNeZeroInvariantAffineChange
import Definitions.hex_0b.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_VectorsLinearMapsBoundedDenominatorsAtPrime
import Definitions.hex_53.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RationalFractionsRepresentPrimeNormQuotient
import Definitions.hex_4c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TwistPrimeDatumIntegralSupportAndInvariant
import Definitions.hex_2b.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemZmuOfPowPred
import Definitions.hex_cf.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PrimeConditionsSelectedSet
import Definitions.hex_ae.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiInvarianceUnramifiedPlace
import Definitions.hex_51.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiInvarianceRamifiedPlaceFlat
import Definitions.hex_fe.hex_10.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PhiInvarianceRamifiedPlaceSharp
import Definitions.hex_c6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharacterArgumentFirstParabolicShift
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ff.hex_33.Thm_GlobalTheory_CharVal_MaxV_inv
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_ee.hex_9a.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_inv
import Theorems.hex_44.hex_2b.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_inv
import Theorems.hex_c5.hex_c0.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_inv
import Theorems.hex_fa.hex_0b.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_inv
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col NumberField IsDedekindDomain Classical GlobalTheory.QNormal
noncomputable section
open GlobalTheory GlobalTheory.UnfoldLaw
namespace GlobalTheory.UnfoldLaw
theorem _root_.solution {V K : Type} [AddCommGroup V] [Field K] [CharZero K] {M₀ M M₁ : AddSubgroup V} (S : Finset V)
    (h0 : M₀ ≤ M) (h1 : M ≤ M₁) (sep : ∀ s ∈ S, ∀ s' ∈ S, s - s' ∈ M₀ → s = s') (cov : ∀ v ∈ M₁, ∃ s ∈ S, v - s ∈ M₀)
    (T : V ≃ V) (hT : ∀ s t, T s - T t ∈ M ↔ s - t ∈ M) (f : V → K) (inv : ∀ v, ∀ u ∈ M, f (v + u) = f v)
    (s1 : ∀ t, f t ≠ 0 → t ∈ M₁) (s2 : ∀ t, f (T t) ≠ 0 → t ∈ M₁) : ∑ t ∈ S, f (T t) = ∑ t ∈ S, f t := by
  have hle : ∀ u u', u' ∈ M₁ → (S.filter fun s => s - u ∈ M).card ≤ (S.filter fun s => s - u' ∈ M).card := by
    intro u u' hu'
    have hex : ∀ v, ∃ s, v ∈ M₁ → s ∈ S ∧ v - s ∈ M₀ := fun v => by
      by_cases hv : v ∈ M₁
      · obtain ⟨s, a, b⟩ := cov v hv
        exact ⟨s, fun _ => ⟨a, b⟩⟩
      · exact ⟨0, fun h => absurd h hv⟩
    choose ρ hρ using hex
    have key : ∀ s ∈ S.filter fun s => s - u ∈ M, ρ (s - u + u') ∈ S ∧ s - u + u' - ρ (s - u + u') ∈ M₀ := fun s hs =>
      hρ _ (add_mem (h1 (Finset.mem_filter.1 hs).2) hu')
    refine Finset.card_le_card_of_injOn (fun s => ρ (s - u + u')) (fun s hs => ?_) fun s hs s' hs' e => ?_
    · have hs := Finset.mem_coe.1 hs
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨(key s hs).1, ?_⟩)
      convert sub_mem (Finset.mem_filter.1 hs).2 (h0 (key s hs).2) using 1
      abel
    · have hs := Finset.mem_coe.1 hs
      have hs' := Finset.mem_coe.1 hs'
      refine sep s (Finset.mem_filter.1 hs).1 s' (Finset.mem_filter.1 hs').1 ?_
      have := sub_mem (key s hs).2 (key s' hs').2
      dsimp only at e
      rw [e] at this
      convert this using 1
      abel
  have hc : ∀ u ∈ M₁, (S.filter fun s => s - u ∈ M).card = (S.filter fun s => s - 0 ∈ M).card := fun u hu =>
    le_antisymm (hle _ _ (zero_mem _)) (hle _ _ hu)
  have hN : (((S.filter fun s => s - 0 ∈ M).card : ℕ) : K) ≠ 0 := by
    obtain ⟨s, a, b⟩ := cov 0 (zero_mem _)
    exact Nat.cast_ne_zero.2 (Finset.card_ne_zero.2 ⟨s, Finset.mem_filter.2 ⟨a, by simpa using h0 b⟩⟩)
  refine mul_left_cancel₀ hN ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  have e1 : ∀ s, (((S.filter fun s => s - 0 ∈ M).card : ℕ) : K) * f (T s) = ∑ t ∈ S, if t - T s ∈ M then f t else 0 := by
    intro s
    have : ∀ t ∈ S, (if t - T s ∈ M then f t else 0) = if t - T s ∈ M then f (T s) else 0 := fun t _ => by
      split_ifs with h
      · rw [← inv (T s) _ h, add_sub_cancel]
      · rfl
    rw [Finset.sum_congr rfl this, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    by_cases h : f (T s) = 0
    · simp [h]
    · rw [hc _ (s1 _ h)]
  have e2 : ∀ t, (((S.filter fun s => s - 0 ∈ M).card : ℕ) : K) * f t = ∑ s ∈ S, if t - T s ∈ M then f t else 0 := by
    intro t
    obtain ⟨t, rfl⟩ := T.surjective t
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    by_cases h : f (T t) = 0
    · simp [h]
    · rw [← hc _ (s2 _ h)]
      congr 3
      refine Finset.filter_congr fun s _ => ?_
      rw [hT, ← neg_mem_iff, neg_sub]
  simp only [e1, e2]
  exact Finset.sum_comm
end GlobalTheory.UnfoldLaw
