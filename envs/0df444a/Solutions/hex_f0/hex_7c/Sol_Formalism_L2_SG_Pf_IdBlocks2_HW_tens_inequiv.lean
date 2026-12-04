-- Prove2me | solution 1 for Formalism.L2.SG.Pf.IdBlocks2.HW.tens_inequiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T14:10:43.421648+00:00
-- url     : https://prove2.me/submissions/0174f7f5-0db8-431c-9139-bd856a8ef660

import Definitions.hex_f1.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdBlocks
import Definitions.hex_3d.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_Vanish
import Definitions.hex_c0.hex_29.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingNumericalData
import Definitions.hex_58.hex_0e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_DistinctWordsDistinctParameters
import Theorems.hex_89.hex_c6.Thm_P2M_Formalism_L2_SG_Pf_IdBlocks2_HW_jm_allPos__3cbf24085a59
import Theorems.hex_bd.hex_e9.Thm_Formalism_L2_SG_Pf_IdBlocks2_HW_kset_star
import Theorems.hex_18.hex_16.Thm_Formalism_L2_SG_Pf_IdBlocks2_HW_kset_mul_star
import Theorems.hex_68.hex_dd.Thm_Formalism_L2_SG_Pf_IdBlocks2_HW_hc_inner
import Theorems.hex_a4.hex_f6.Thm_Formalism_L2_SG_Pf_IdBlocks2_HW_hc_inv
import Theorems.hex_9c.hex_7b.Thm_Formalism_L2_SG_Pf_IdBlocks2_HW_hc_mul
import Theorems.hex_85.hex_aa.Thm_Formalism_L2_SG_Pf_IdBlocks2_HW_hcType_inequiv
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
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open scoped InnerProductSpace ComplexConjugate
open Matrix
open scoped InnerProductSpace ComplexConjugate
open Matrix Formalism.MainNotions.S
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.IdBlocks2 Formalism.L2.SG.Pf.IdBlocks2.HW
open Formalism.L2.SG.Pf.IdBlocks2.TensIrr
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
  {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, InnerProductSpace ℂ (V i)]
  {V' : ι → Type*} [∀ i, NormedAddCommGroup (V' i)] [∀ i, InnerProductSpace ℂ (V' i)]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {W' : Type*} [NormedAddCommGroup W'] [InnerProductSpace ℂ W']
namespace Formalism.L2.SG.Pf.IdBlocks2.HW
theorem _root_.solution [FiniteDimensional ℂ W] [FiniteDimensional ℂ W'] [∀ i, FiniteDimensional ℂ (V i)]
    [∀ i, FiniteDimensional ℂ (V' i)]
    (tens : (∀ i, V i) → W) (hin : ∀ x y, ⟪tens x, tens y⟫_ℂ = ∏ i, ⟪x i, y i⟫_ℂ)
    (hspan : Submodule.span ℂ (Set.range tens) = ⊤)
    (tens' : (∀ i, V' i) → W') (hin' : ∀ x y, ⟪tens' x, tens' y⟫_ℂ = ∏ i, ⟪x i, y i⟫_ℂ)
    (hspan' : Submodule.span ℂ (Set.range tens') = ⊤)
    {G : Type*} (H : Set G) (π : G → (W →ₗ[ℂ] W)) (π' : G → (W' →ₗ[ℂ] W'))
    (hiso : ∀ s ∈ H, ∀ p q, ⟪π s p, π s q⟫_ℂ = ⟪p, q⟫_ℂ)
    (i₀ : ι) {u u' : Fin k → ℝ} (σ : Matrix (Fin k) (Fin k) ℂ → (V i₀ →L[ℂ] V i₀))
    (σ' : Matrix (Fin k) (Fin k) ℂ → (V' i₀ →L[ℂ] V' i₀)) (hσ : IsHCTypeU k u σ) (hσ' : IsHCTypeU k u' σ')
    (huu : u ≠ u') (A : Matrix (Fin k) (Fin k) ℂ) (hA : A ∈ Formalism.REAL.Kset (allPos k))
    (hlift : ∀ g ∈ Formalism.REAL.Kset (allPos k), ∃ s ∈ H,
      (∀ x, π s (tens x) = tens (Function.update x i₀ (σ g (x i₀)))) ∧
      ∀ x, π' s (tens' x) = tens' (Function.update x i₀ (σ' (Aᴴ * g * A) (x i₀))))
    (T : W' →ₗ[ℂ] W) (hT : ∀ s ∈ H, ∀ w, T (π' s w) = π s (T w)) : T = 0 := by
  have hmemK : ∀ a ∈ Formalism.REAL.Kset (allPos k), ∀ b ∈ Formalism.REAL.Kset (allPos k),
      a * b ∈ Formalism.REAL.Kset (allPos k) := by
    intro a ha b hb
    refine ⟨Submonoid.mul_mem _ ha.1 hb.1, ?_⟩
    rw [jm_allPos', Matrix.mul_one, Matrix.one_mul]
  have hAs : Aᴴ ∈ Formalism.REAL.Kset (allPos k) := kset_star hA
  have hKg : ∀ g ∈ Formalism.REAL.Kset (allPos k), Aᴴ * g * A ∈ Formalism.REAL.Kset (allPos k) :=
    fun g hg => hmemK _ (hmemK _ hAs _ hg) _ hA
  suffices hc : ∀ z x, ⟪tens z, T (tens' x)⟫_ℂ = 0 by
    apply LinearMap.ext_on_range hspan'
    intro x
    rw [LinearMap.zero_apply]
    apply eq_of_inner_tens tens hspan
    intro z
    rw [hc z x, inner_zero_right]
  intro z x
  set M : V' i₀ →ₗ[ℂ] V i₀ :=
    LinearMap.adjoint (intersection_update_fsHerm_neg_one tens hin hspan z i₀) ∘ₗ T ∘ₗ intersection_update_fsHerm_neg_one tens' hin' hspan' x i₀ with hMdef
  have hMinner : ∀ p q, ⟪p, M q⟫_ℂ =
      ⟪tens (Function.update z i₀ p), T (tens' (Function.update x i₀ q))⟫_ℂ := by
    intro p q
    rw [hMdef, LinearMap.comp_apply, LinearMap.adjoint_inner_right]
    rfl
  have hstar : ∀ g ∈ Formalism.REAL.Kset (allPos k), ∀ p q,
      ⟪σ g p, M (σ' (Aᴴ * g * A) q)⟫_ℂ = ⟪p, M q⟫_ℂ := by
    intro g hg p q
    obtain ⟨s, hs, h1, h2⟩ := hlift g hg
    rw [hMinner, hMinner]
    have e1 := h1 (Function.update z i₀ p)
    have e2 := h2 (Function.update x i₀ q)
    simp at e1 e2
    rw [← e1, ← e2, hT s hs, hiso s hs]
  have hMint : ∀ g ∈ Formalism.REAL.Kset (allPos k), ∀ q, M (σ' (Aᴴ * g * A) q) = σ g (M q) := by
    intro g hg q
    apply ext_inner_left ℂ
    intro y
    obtain ⟨p, rfl⟩ : ∃ p, y = σ g p := ⟨σ gᴴ y, by
      have h := hc_inv hσ (kset_star hg) y
      rw [Matrix.conjTranspose_conjTranspose] at h
      exact h.symm⟩
    rw [hstar g hg p q, hc_inner hσ hg]
  have hN : ∀ g ∈ Formalism.REAL.Kset (allPos k), ∀ q,
      (M ∘ₗ (σ' Aᴴ : V' i₀ →ₗ[ℂ] V' i₀)) (σ' g q) = σ g ((M ∘ₗ (σ' Aᴴ : V' i₀ →ₗ[ℂ] V' i₀)) q) := by
    intro g hg q
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
    rw [← hMint g hg]
    congr 1
    rw [← hc_mul hσ' hAs hg q, ← hc_mul hσ' (hKg g hg) hAs q, Matrix.mul_assoc (Aᴴ * g),
      kset_mul_star hA, Matrix.mul_one]
  have hN0 := hcType_inequiv hσ hσ' huu (M ∘ₗ (σ' Aᴴ : V' i₀ →ₗ[ℂ] V' i₀)) hN
  have hM0 : ∀ q, M q = 0 := by
    intro q
    have h := LinearMap.congr_fun hN0 (σ' A q)
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, LinearMap.zero_apply] at h
    rwa [hc_inv hσ' hA q] at h
  have hfin := hMinner (z i₀) (x i₀)
  rw [hM0, inner_zero_right] at hfin
  simpa using hfin.symm
end Formalism.L2.SG.Pf.IdBlocks2.HW
