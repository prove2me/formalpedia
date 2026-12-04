-- Prove2me | solution 1 for PI.SchurPlaces.schurCoreA_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:24:57.282249+00:00
-- url     : https://prove2.me/submissions/40e828f5-6016-4bab-8156-9ba7a73db07a

import Mathlib
import Definitions.hex_a9.hex_cb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SchurCoreA
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Definitions.hex_d7.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ClmEqZeroOfSpan
import Theorems.hex_b6.hex_dd.Thm_PI_SchurPlaces_prod_upd_left
import Theorems.hex_29.hex_9d.Thm_PI_SchurPlaces_clm_eq_zero_of_span
import Theorems.hex_87.hex_e1.Thm_PI_SchurPlaces_memU_iff
import Theorems.hex_1b.hex_08.Thm_PI_SchurPlaces_memU_mul
import Theorems.hex_cb.hex_65.Thm_PI_SchurPlaces_memU_star
import Theorems.hex_a1.hex_9b.Thm_PI_SchurPlaces_memU_rinv
import Theorems.hex_ce.hex_71.Thm_PI_SchurPlaces_memU_one
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_15.hex_58.Thm_Formalism_L2_S_locC_Fp
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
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


section
noncomputable section
open scoped InnerProductSpace
open Matrix Formalism.MainNotions.S
namespace PI.SchurPlaces
section Tens
variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → Type} [∀ i, NormedAddCommGroup (V i)]
  [∀ i, InnerProductSpace ℂ (V i)] {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
variable (tens : (∀ i, V i) → W) (hin : ∀ x y, ⟪tens x, tens y⟫_ℂ = ∏ i, ⟪x i, y i⟫_ℂ)
  (hspan : Submodule.span ℂ (Set.range tens) = ⊤)
end Tens
private theorem inner_apply_eq_inner_conjTranspose_apply_of_isHCTypeU {k : ℕ} {u : Fin k → ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {σ : Matrix (Fin k) (Fin k) ℂ → H →L[ℂ] H} (hσ : IsHCTypeU k u σ) {h : Matrix (Fin k) (Fin k) ℂ}
    (hh : h ∈ UJset (allPos k)) (v w : H) : ⟪v, σ h w⟫_ℂ = ⟪σ hᴴ v, w⟫_ℂ := by
  obtain ⟨_, _, ⟨⟨h1, hmul⟩, hnorm, _⟩, _⟩ := hσ
  have hs : hᴴ ∈ UJset (allPos k) := memU_star hh
  have e : hᴴ * h = 1 := (memU_iff h).mp hh
  have hinv : σ hᴴ (σ h w) = w := by
    rw [← ContinuousLinearMap.comp_apply, ← hmul _ hs _ hh, e, h1, ContinuousLinearMap.one_apply]
  let L : H →ₗᵢ[ℂ] H := ⟨(σ hᴴ : H →ₗ[ℂ] H), fun x => hnorm _ hs x⟩
  have key := L.inner_map_map v (σ h w)
  change ⟪σ hᴴ v, σ hᴴ (σ h w)⟫_ℂ = _ at key
  rw [hinv] at key
  exact key.symm
private theorem inner_tens_apply_eq_inner_update_adjoint {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → Type} [∀ i, NormedAddCommGroup (V i)]
    [∀ i, InnerProductSpace ℂ (V i)] {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    (tens : (∀ i, V i) → W) (hin : ∀ x y, ⟪tens x, tens y⟫_ℂ = ∏ i, ⟪x i, y i⟫_ℂ)
    (hspan : Submodule.span ℂ (Set.range tens) = ⊤) (i₀ : ι) (f g : V i₀ →L[ℂ] V i₀)
    (hfg : ∀ a b, ⟪a, f b⟫_ℂ = ⟪g a, b⟫_ℂ) (T : W →L[ℂ] W)
    (hT : ∀ z, T (tens z) = tens (Function.update z i₀ (f (z i₀)))) (y : ∀ i, V i) (w : W) :
    ⟪tens y, T w⟫_ℂ = ⟪tens (Function.update y i₀ (g (y i₀))), w⟫_ℂ := by
  have hw : w ∈ Submodule.span ℂ (Set.range tens) := by rw [hspan]; trivial
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z, rfl⟩ := hx
    rw [hT, hin, hin, prod_upd_right, prod_upd_left, hfg]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, inner_add_right, inner_add_right, ha, hb]
  | smul c a _ ha => rw [map_smul, inner_smul_right, inner_smul_right, ha]
end PI.SchurPlaces
end
end

set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
open Matrix Formalism.MainNotions.S
open PI PI.SchurPlaces
namespace PI.SchurPlaces
theorem _root_.solution (h7 : Formalism.MainNotions.NonGenericAndKTwoTheorems.adm7) : SchurCoreA := by
  classical
  unfold SchurCoreA
  intro k ι _ V V' _ _ _ _ _ _ W W' _ _ _ _ _ _ tens tens' hin hspan hin' hspan' π π' lam lam' hπ hπ' i₀ hne C hC P hP
  have hπ1 : ∀ i, π i 1 = 1 := fun i => by
    obtain ⟨_, _, ⟨⟨h1, _⟩, _⟩, _⟩ := hπ i
    exact h1
  have hπ'1 : ∀ i, π' i 1 = 1 := fun i => by
    obtain ⟨_, _, ⟨⟨h1, _⟩, _⟩, _⟩ := hπ' i
    exact h1
  have hπ'mul : ∀ a ∈ UJset (allPos k), ∀ b ∈ UJset (allPos k), π' i₀ (a * b) = π' i₀ a ∘L π' i₀ b := by
    obtain ⟨_, _, ⟨⟨_, hm⟩, _⟩, _⟩ := hπ' i₀
    exact hm
  have key : ∀ h ∈ UJset (allPos k), ∀ (y : ∀ i, V i) (y' : ∀ i, V' i),
      ⟪tens y, P (tens' (Function.update y' i₀ (π' i₀ (C i₀ * h * (C i₀)ᴴ) (y' i₀))))⟫_ℂ =
        ⟪tens (Function.update y i₀ (π i₀ hᴴ (y i₀))), P (tens' y')⟫_ℂ := by
    intro h hh y y'
    have hM : ∀ i, Function.update (fun _ => (1 : Matrix (Fin k) (Fin k) ℂ)) i₀ h i ∈ UJset (allPos k) := by
      intro i
      by_cases hi : i = i₀
      · subst hi
        simpa using hh
      · rw [Function.update_of_ne hi]
        exact memU_one k
    obtain ⟨A, B, hA, hB, hAB⟩ := hP _ hM
    have hA' : ∀ z, A (tens z) = tens (Function.update z i₀ (π i₀ h (z i₀))) := by
      intro z
      rw [hA]
      congr 1
      funext i
      by_cases hi : i = i₀
      · subst hi
        simp
      · simp [Function.update_of_ne hi, hπ1]
    have hB' : ∀ z, B (tens' z) = tens' (Function.update z i₀ (π' i₀ (C i₀ * h * (C i₀)ᴴ) (z i₀))) := by
      intro z
      rw [hB]
      congr 1
      funext i
      by_cases hi : i = i₀
      · subst hi
        simp
      · simp [Function.update_of_ne hi, memU_rinv (hC i), hπ'1]
    rw [← hB', ← ContinuousLinearMap.comp_apply P B, ← hAB, ContinuousLinearMap.comp_apply]
    exact inner_tens_apply_eq_inner_update_adjoint tens hin hspan i₀ (π i₀ h) (π i₀ hᴴ) (fun a b => inner_apply_eq_inner_conjTranspose_apply_of_isHCTypeU (hπ i₀) hh a b) A hA' y _
  have main : ∀ (x : ∀ i, V i) (x' : ∀ i, V' i), ⟪tens x, P (tens' x')⟫_ℂ = 0 := by
    intro x x'
    obtain ⟨Q, hQ⟩ : ∃ Q : V' i₀ →L[ℂ] V i₀, ∀ p q,
        ⟪p, Q q⟫_ℂ = ⟪tens (Function.update x i₀ p), P (tens' (Function.update x' i₀ q))⟫_ℂ := by
      let S : V i₀ →L[ℂ] W := LinearMap.toContinuousLinearMap (insertLocal tens hin hspan x i₀)
      let S' : V' i₀ →L[ℂ] W' := LinearMap.toContinuousLinearMap (insertLocal tens' hin' hspan' x' i₀)
      refine ⟨ContinuousLinearMap.adjoint S ∘L P ∘L S', fun p q => ?_⟩
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
      rfl
    have hint : ∀ h ∈ UJset (allPos k), Q ∘L π' i₀ (C i₀ * h * (C i₀)ᴴ) = π i₀ h ∘L Q := by
      intro h hh
      ext q
      apply ext_inner_left ℂ
      intro p
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hQ, inner_apply_eq_inner_conjTranspose_apply_of_isHCTypeU (hπ i₀) hh, hQ]
      have e := key h hh (Function.update x i₀ p) (Function.update x' i₀ q)
      simp only [Function.update_idem, Function.update_self] at e
      exact e
    have hc := hC i₀
    have hR : ∀ h ∈ UJset (allPos k), (Q ∘L π' i₀ (C i₀)) ∘L π' i₀ h = π i₀ h ∘L (Q ∘L π' i₀ (C i₀)) := by
      intro h hh
      have hch : C i₀ * h ∈ UJset (allPos k) := memU_mul hc hh
      have hchc : C i₀ * h * (C i₀)ᴴ ∈ UJset (allPos k) := memU_mul hch (memU_star hc)
      have e : C i₀ * h = C i₀ * h * (C i₀)ᴴ * C i₀ := by
        rw [Matrix.mul_assoc (C i₀ * h), (memU_iff _).mp hc, Matrix.mul_one]
      rw [ContinuousLinearMap.comp_assoc, ← hπ'mul _ hc _ hh, e, hπ'mul _ hchc _ hc,
        ← ContinuousLinearMap.comp_assoc Q, hint h hh, ContinuousLinearMap.comp_assoc (π i₀ h)]
    have hR0 : Q ∘L π' i₀ (C i₀) = 0 :=
      h7 k (lam i₀) (lam' i₀) (V i₀) (V' i₀) (π i₀) (π' i₀) (hπ i₀) (hπ' i₀) hne _ hR
    have hQ0 : Q = 0 := by
      have e1 : π' i₀ (C i₀) ∘L π' i₀ (C i₀)ᴴ = 1 := by
        rw [← hπ'mul _ hc _ (memU_star hc), memU_rinv hc, hπ'1]
      calc Q = Q ∘L (π' i₀ (C i₀) ∘L π' i₀ (C i₀)ᴴ) := by
            rw [e1]
            ext
            simp
        _ = (Q ∘L π' i₀ (C i₀)) ∘L π' i₀ (C i₀)ᴴ := (ContinuousLinearMap.comp_assoc _ _ _).symm
        _ = 0 := by rw [hR0, ContinuousLinearMap.zero_comp]
    have e2 := hQ (x i₀) (x' i₀)
    rw [Function.update_eq_self, Function.update_eq_self, hQ0] at e2
    simpa using e2.symm
  apply clm_eq_zero_of_span hspan' P
  rintro w ⟨x', rfl⟩
  exact eq_of_inner_span (a := P (tens' x')) (b := 0) tens hspan (fun x => by rw [main x x', inner_zero_right])
end PI.SchurPlaces
