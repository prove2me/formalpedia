-- Prove2me | solution 1 for GlobalTheory.LowTypeDetermined.eq_zero_of_translates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:39:05.89249+00:00
-- url     : https://prove2.me/submissions/f34b368d-eca4-4fad-b715-f23e2bcbb1ec

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_ff.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothVecLowKSub
import Definitions.hex_97.hex_25.Def_Development_AbelianVarietyTheory_Counterexamples_RotationExamples_SobolevContinuityLowGeneration
import Definitions.hex_62.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiplicitySpaceEqZeroOfLowestKTypes
import Theorems.hex_f9.hex_63.Thm_GlobalTheory_LowTypeDetermined_smoothAll_le
import Theorems.hex_95.hex_81.Thm_GlobalTheory_LowTypeDetermined_exists_word
import Theorems.hex_dc.hex_50.Thm_GlobalTheory_LowTypeDetermined_exists_adjoint
import Theorems.hex_b7.hex_5b.Thm_GlobalTheory_LowTypeDetermined_translate_mem
import Theorems.hex_8c.hex_42.Thm_GlobalTheory_LowTypeDetermined_continuous_word_orbit
import Theorems.hex_62.hex_a3.Thm_GlobalTheory_LowTypeDetermined_exists_factor
import Theorems.hex_87.hex_10.Thm_GlobalTheory_LowTypeDetermined_dense_of_irred
import Theorems.hex_f9.hex_41.Thm_GlobalTheory_LowTypeDetermined_continuous_garding
import Theorems.hex_20.hex_64.Thm_GlobalTheory_LowTypeDetermined_eq_zero_of_bumps
import Theorems.hex_86.hex_d7.Thm_GlobalTheory_LowTypeDetermined_isUnit_gram
import Theorems.hex_a6.hex_cb.Thm_GlobalTheory_LowTypeDetermined_conj_inv_mem
import Theorems.hex_3a.hex_90.Thm_GlobalTheory_LowTypeDetermined_conj_conj
import Theorems.hex_fe.hex_1f.Thm_GlobalTheory_LowTypeDetermined_isURepOn_conj
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_63.hex_86.Thm_Formalism_L2_Col_Deco_Ok_ext_on
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c5.hex_28.Thm_Formalism_REAL_isClosedEmbeddingMatrix
import Theorems.hex_bc.hex_b9.Thm_GlobalTheory_GardingVec_conj_mem
import Theorems.hex_f5.hex_aa.Thm_GlobalTheory_GardingVec_exists_garding
import Theorems.hex_cf.hex_38.Thm_GlobalTheory_GardingVec_list_prod_mem
import Theorems.hex_90.hex_ab.Thm_GlobalTheory_LowTypeRestriction_contDiff_garding
import Theorems.hex_d5.hex_bf.Thm_GlobalTheory_LowTypeRestriction_garding_apply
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
open MeasureTheory Matrix
open scoped ContDiff Topology InnerProductSpace
open GlobalTheory GlobalTheory.LowTypeDetermined
open Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GardingVec GlobalTheory.LowTypeRestriction
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {G : Matrix (Fin n) (Fin n) ℂ} {ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
variable {ε : Fin n → Bool} {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} {P : Matrix (Fin n) (Fin n) ℂ}
namespace GlobalTheory.LowTypeDetermined
theorem _root_.solution [CompleteSpace H] (hσ : IsURepOn (UJset ε) σ) (hi : IsIrredOn (UJset ε) σ)
    (hP : IsUnit P) (h : Pᴴ * Formalism.REAL.Jm ε * P = G) {ℓ : H →ₗ[ℂ] ℂ}
    (hℓ : Sobolev₂ (lie G) (fun g => σ (P * g * P⁻¹)) ℓ) {u : H} (hu : u ∈ smooth G fun g => σ (P * g * P⁻¹))
    (hu0 : u ≠ 0) (h0 : ∀ g ∈ UJset ε, ℓ (σ g u) = 0) {w : H} (hw : w ∈ smooth G fun g => σ (P * g * P⁻¹)) :
    ℓ w = 0 := by
  obtain ⟨hemb, -⟩ := Formalism.REAL.isClosedEmbeddingMatrix n ε
  have hG := isUnit_gram hP h
  have hρ := isURepOn_conj hσ hP h
  set ρ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H) := fun g => σ (P * g * P⁻¹) with hρdef
  have hσρ : ∀ g, ρ (P⁻¹ * g * P) = σ g := fun g => congrArg σ (conj_conj hP g)
  haveI : Nontrivial H := ⟨u, 0, hu0⟩
  have hd : Dense (smoothAll G ρ : Set H) := by
    refine dense_of_irred hi (fun g hg v hv k x hx hxG => ?_) ?_
    · have hg' := conj_inv_mem hP h hg
      have h1 := hv k (fun t => x t * (P⁻¹ * g * P)) (hx.mul contDiff_const) fun t => by
        have := list_prod_mem (G := G) [x t, P⁻¹ * g * P] (by
          intro y hy
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl
          exacts [hxG t, hg'])
        rwa [List.prod_cons, List.prod_singleton] at this
      convert h1 using 2 with t
      rw [hρ.1.2 _ (hxG t) _ hg', hσρ]; rfl
    · obtain ⟨v, hv, hs⟩ := exists_garding hσ
      exact (Submodule.ne_bot_iff _).2 ⟨v, fun k x hx hxG => hs k _
        ((contDiff_const.mul hx).mul contDiff_const) fun t => conj_mem hP h (hxG t), hv⟩
  have hd' : Dense (smooth G ρ : Set H) := hd.mono (smoothAll_le hG)
  have htr : ∀ v ∈ smooth G ρ, ∀ g ∈ UJset ε, σ g v ∈ smooth G ρ := fun v hv g hg => by
    rw [← hσρ]; exact translate_mem hG hρ (conj_inv_mem hP h hg) hv
  have hcont : ∀ l : List (Matrix (Fin n) (Fin n) ℂ), (∀ X ∈ l, X ∈ lie G) → ∀ v ∈ smooth G ρ,
      Continuous fun g : Formalism.REAL.UJ ε => l.foldr (dRep ρ) (σ (umat g) v) := fun l hl v hv => by
    simp only [← hσρ]
    exact continuous_word_orbit hG hρ hd ((continuous_const.mul hemb.continuous).mul continuous_const)
      (fun g => conj_inv_mem hP h g.2) l hl hv
  obtain ⟨m, S, Λ, hS, hΛ⟩ := exists_factor hG hρ hℓ
  have hF : Continuous fun g : Formalism.REAL.UJ ε => ℓ (σ (umat g) w) := by
    simp only [fun g : Formalism.REAL.UJ ε => hΛ _ (htr w hw (umat g) g.2)]
    exact continuous_finset_sum _ fun i _ => (Λ i).continuous.comp (hcont _ (hS i) w hw)
  have key := eq_zero_of_bumps hF fun φ hφ hφc => ?_
  · have e : σ (umat (1 : Formalism.REAL.UJ ε)) = 1 := hσ.1.1
    rwa [e] at key
  have hψ : Continuous fun g : Formalism.REAL.UJ ε => φ (umat g) := hφ.continuous.comp hemb.continuous
  have hψc : HasCompactSupport fun g : Formalism.REAL.UJ ε => φ (umat g) := hφc.comp_isClosedEmbedding hemb
  set γ := garding hσ hφ.continuous hφc with hγ
  have hγs : ∀ x, γ x ∈ smooth G ρ := fun x => smoothAll_le hG fun k y hy hyG =>
    contDiff_garding hσ hφ hφc x k _ ((contDiff_const.mul hy).mul contDiff_const) fun t => conj_mem hP h (hyG t)
  have hint : ∀ l : List (Matrix (Fin n) (Fin n) ℂ), (∀ X ∈ l, X ∈ lie G) → ∀ v ∈ smooth G ρ,
      Integrable (fun g : Formalism.REAL.UJ ε => φ (umat g) • l.foldr (dRep ρ) (σ (umat g) v)) (Formalism.REAL.muG ε) :=
    fun l hl v hv => (hψ.smul (hcont l hl v hv)).integrable_of_hasCompactSupport hψc.smul_right

  have hex : ∀ l : List (Matrix (Fin n) (Fin n) ℂ), (∀ X ∈ l, X ∈ lie G) → ∀ v ∈ smooth G ρ,
      l.foldr (dRep ρ) (γ v) =
        ∫ g : Formalism.REAL.UJ ε, φ (umat g) • l.foldr (dRep ρ) (σ (umat g) v) ∂(Formalism.REAL.muG ε) := by
    intro l hl v hv
    refine hd'.eq_of_inner_right ℂ fun y hy => ?_
    obtain ⟨y', hy'⟩ := exists_adjoint hG hρ l hl y hy
    rw [hy' _ (hγs v), show γ v = _ from garding_apply hσ hφ.continuous hφc v,
      ← integral_inner (integrable_garding hσ hφ.continuous hφc v),
      ← integral_inner (hint l hl v hv)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    simp only [← Complex.coe_smul, inner_smul_right]
    rw [hy' _ (htr v hv _ g.2)]
  have hform : ∀ v ∈ smooth G ρ,
      ℓ (γ v) = ∫ g : Formalism.REAL.UJ ε, φ (umat g) • ℓ (σ (umat g) v) ∂(Formalism.REAL.muG ε) := by
    intro v hv
    rw [hΛ _ (hγs v)]
    simp only [fun i => hex _ (hS i) v hv, fun i => ((Λ i).integral_comp_comm (hint _ (hS i) v hv)).symm]
    rw [← integral_finset_sum _ fun i _ => (Λ i).integrable_comp (hint _ (hS i) v hv)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    simp only [hΛ _ (htr v hv (umat g) g.2), Finset.smul_sum, ContinuousLinearMap.map_smul_of_tower]

  have hbd : Continuous fun x => ℓ (γ x) := by
    simp only [fun x => hΛ _ (hγs x)]
    refine continuous_finset_sum _ fun i _ => (Λ i).continuous.comp ?_
    obtain ⟨L, hL⟩ := exists_word hG hρ (S i) (hS i)
    let A : H →ₗ[ℂ] H := (smooth G ρ).subtype ∘ₗ L ∘ₗ γ.codRestrict _ hγs
    have hA : ∀ x, A x = (S i).foldr (dRep ρ) (γ x) := fun x => hL _
    simp only [← hA]
    refine A.continuous_of_seq_closed_graph fun s x z hs hz => hd'.eq_of_inner_right ℂ fun y hy => ?_
    obtain ⟨y', hy'⟩ := exists_adjoint hG hρ _ (hS i) y hy
    have h1 : Filter.Tendsto (fun j => ⟪y, A (s j)⟫_ℂ) Filter.atTop (𝓝 ⟪y, z⟫_ℂ) := tendsto_const_nhds.inner hz
    simp only [hA, fun x => hy' _ (hγs x)] at h1 ⊢
    exact tendsto_nhds_unique h1
      (tendsto_const_nhds.inner (((continuous_garding hσ hφ.continuous hφc).tendsto x).comp hs))

  have hmul : ∀ a ∈ UJset ε, ∀ b ∈ UJset ε, a * b ∈ UJset ε := fun a ha b hb => by
    have e1 : aᴴ * Formalism.REAL.Jm ε * a = Formalism.REAL.Jm ε := ha
    have e2 : bᴴ * Formalism.REAL.Jm ε * b = Formalism.REAL.Jm ε := hb
    show (a * b)ᴴ * Formalism.REAL.Jm ε * (a * b) = Formalism.REAL.Jm ε
    calc (a * b)ᴴ * Formalism.REAL.Jm ε * (a * b) = bᴴ * (aᴴ * Formalism.REAL.Jm ε * a) * b := by
          simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by rw [e1, e2]
  have hact : ∀ a ∈ UJset ε, ∀ b ∈ UJset ε, σ a (σ b u) = σ (a * b) u := fun a ha b hb => by
    rw [hσ.1.2 a ha b hb]; rfl
  have hdu : Dense (Submodule.span ℂ ((fun g => σ g u) '' UJset ε) : Set H) := by
    refine dense_of_irred hi (fun g hg v hv => ?_) ?_
    · refine (Submodule.map_span_le (σ g : H →ₗ[ℂ] H) _ _).2 ?_ ⟨v, hv, rfl⟩
      rintro _ ⟨b, hb, rfl⟩
      exact Submodule.subset_span ⟨g * b, hmul g hg b hb, (hact g hg b hb).symm⟩
    · refine (Submodule.ne_bot_iff _).2 ⟨u, Submodule.subset_span ⟨1, (1 : Formalism.REAL.UJ ε).2, ?_⟩, hu0⟩
      show σ 1 u = u
      rw [hσ.1.1]; rfl
  have hz : (fun x => ℓ (γ x)) = fun _ => 0 := by
    refine Continuous.ext_on hdu hbd continuous_const fun v hv => ?_
    have : Submodule.span ℂ ((fun g => σ g u) '' UJset ε) ≤ LinearMap.ker (ℓ ∘ₗ γ) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨b, hb, rfl⟩
      show ℓ (γ (σ b u)) = 0
      rw [hform _ (htr u hu b hb)]
      simp only [fun g : Formalism.REAL.UJ ε => (congrArg ℓ (hact (umat g) g.2 b hb)).trans (h0 _ (hmul _ g.2 b hb)),
        smul_zero, integral_zero]
    exact this hv
  rw [← hform w hw]
  exact congrFun hz w
end GlobalTheory.LowTypeDetermined
