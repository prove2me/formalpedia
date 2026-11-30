-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LeibPhi.phiMinus_prodGP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:36:46.221796+00:00
-- url     : https://prove2.me/submissions/712de1e0-7aa7-4f73-87e0-92e04644f470

import Mathlib
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
import Definitions.hex_08.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientMapIntertwinesRestrictionStatement
import Definitions.hex_19.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetKernelSpanTwistedCharacterStatement
import Definitions.hex_c3.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientMapInducedSurjectiveIntertwinerStatement
import Definitions.hex_b0.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicUnipotentLeParabolicStatement
import Definitions.hex_df.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicProjUnipotentCharacterCompatStatement
import Definitions.hex_5c.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnipotentLiftParabolicProjStatement
import Definitions.hex_5e.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemParabolicIffMemEmbeddedStatement
import Definitions.hex_b7.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicProjEmbeddingCompatStatement
import Definitions.hex_84.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicDoubleCosetDichotomyStatement
import Definitions.hex_d4.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsClosedParabolicMulEmbeddedMirabolicStatement
import Definitions.hex_8d.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EmbeddedSmallNeighbourhoodFactorStatement
import Definitions.hex_a5.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousParabolicProjStatement
import Definitions.hex_72.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMirabolicEmbeddingStatement
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicUnipotentNormalStatement
import Definitions.hex_36.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactInductionTwistEquivStatement
import Definitions.hex_ce.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactInductionCongrEquivStatement
import Definitions.hex_28.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeFunctorTwistEquivStatement
import Definitions.hex_d3.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusParabolicProjFactorStatement
import Definitions.hex_d9.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiGpCommutationHolds
import Theorems.hex_78.hex_e9.Thm_GlobalTheory_CompanionTheory_LeibPhi_coinv_cInd
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_6e.hex_98.Thm_GlobalTheory_CompanionTheory_BZMirOnto_exists_compactOpen
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_5f.hex_a0.Thm_GlobalTheory_SmGL_isSmooth_extTensor
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_StepData_MaxM_add
import Theorems.hex_ec.hex_a7.Thm_GlobalTheory_T_continuous_mirabolic_embedding
import Theorems.hex_93.hex_cc.Thm_GlobalTheory_T_continuous_parabolic_proj
import Theorems.hex_50.hex_bd.Thm_GlobalTheory_T_embedded_small_neighbourhood_factor
import Theorems.hex_8b.hex_b2.Thm_GlobalTheory_T_exists_unipotent_lift_parabolic_proj
import Theorems.hex_d1.hex_e0.Thm_GlobalTheory_T_isClosed_parabolic_mul_embedded_mirabolic
import Theorems.hex_d8.hex_9b.Thm_GlobalTheory_T_mem_parabolic_iff_mem_embedded
import Theorems.hex_23.hex_81.Thm_GlobalTheory_T_mirabolic_double_coset_dichotomy
import Theorems.hex_f7.hex_58.Thm_GlobalTheory_T_mirabolic_unipotent_le_parabolic
import Theorems.hex_7f.hex_11.Thm_GlobalTheory_T_mirabolic_unipotent_normal
import Theorems.hex_d0.hex_d5.Thm_GlobalTheory_T_parabolic_proj_embedding_compat
import Theorems.hex_11.hex_3a.Thm_GlobalTheory_T_parabolic_proj_unipotent_character_compat
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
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
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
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
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib Topology
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeibPhi
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
namespace GlobalTheory.CompanionTheory.LeibPhi
theorem _root_.solution (ψ : AddChar k Circle) (hψ1 : ψ ≠ 1) {m j : ℕ}
    (a : Representation ℂ (GL (Fin m) k) V) (b : Representation ℂ (Mir k (j + 1)) W)
    (ha : IsSmooth a) (hb : IsSmooth b) :
    Nonempty ((phiMinus k ψ (n := m + j) (prodGP a b)).Equiv (prodGP a (phiMinus k ψ b))) := by
  classical
  have hsm : IsSmooth ((extTensor a b).comp (gpProj k m (j + 1))) := by
    intro w
    exact (isSmooth_extTensor ha hb w).preimage (GlobalTheory.T.continuous_parabolic_proj k m (j + 1))
  have hUH : MirUin k (m + (j + 1)) ≤ MirabolicParabolic k m (j + 1) := GlobalTheory.T.mirabolic_unipotent_le_parabolic k m (j + 1)
  let q : V ⊗[ℂ] W →ₗ[ℂ] V ⊗[ℂ] (TwJacquet b (MirUin k (j + 1)) (mirChar k ψ j)) :=
    LinearMap.lTensor V (twKer b (MirUin k (j + 1)) (mirChar k ψ j)).mkQ
  have hqs : Function.Surjective q := LinearMap.lTensor_surjective _ (Submodule.mkQ_surjective _)
  have hq : ∀ (h : MirabolicParabolic k m j) (hh : embedding₂ k (m + j) h ∈ MirabolicParabolic k m (j + 1)) (w : V ⊗[ℂ] W),
      q (((extTensor a b).comp (gpProj k m (j + 1))) ⟨embedding₂ k (m + j) h, hh⟩ w) =
        ((extTensor a (phiMinus k ψ b)).comp (gpProj k m j)) h (q w) := by
    intro h hh w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul v w =>
      have e := GlobalTheory.T.parabolic_proj_embedding_compat k m j h hh
      show q (extTensor a b (gpProj k m (j + 1) ⟨_, hh⟩) (v ⊗ₜ w)) =
        extTensor a (phiMinus k ψ b) (gpProj k m j h) (q (v ⊗ₜ w))
      rw [e]
      simp only [q, LinearMap.lTensor_tmul, extTensor_tmul]
      rfl
  have hker : ∀ w, q w = 0 ↔ w ∈ Submodule.span ℂ {y | ∃ (u : MirUin k (m + (j + 1))) (v : V ⊗[ℂ] W),
      y = ((extTensor a b).comp (gpProj k m (j + 1))) ⟨u, hUH u.2⟩ v - (mirChar k ψ (m + j) u : ℂ) • v} := by
    intro w
    constructor
    · intro hw
      have hex := lTensor_exact V (LinearMap.exact_subtype_mkQ
        (twKer b (MirUin k (j + 1)) (mirChar k ψ j))) (Submodule.mkQ_surjective _)
      obtain ⟨t, rfl⟩ := (hex w).1 hw
      clear hw
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy =>
        rw [map_add]
        exact Submodule.add_mem _ hx hy
      | tmul v x =>
        obtain ⟨x, hx⟩ := x
        simp only [LinearMap.lTensor_tmul, Submodule.subtype_apply]
        induction hx using Submodule.span_induction with
        | zero => simp
        | add x y _ _ hx hy =>
          rw [TensorProduct.tmul_add]
          exact Submodule.add_mem _ hx hy
        | smul c x _ hx =>
          rw [TensorProduct.tmul_smul]
          exact Submodule.smul_mem _ c hx
        | mem x hx =>
          obtain ⟨n, w', rfl⟩ := hx
          obtain ⟨u, hh, e⟩ := GlobalTheory.T.exists_unipotent_lift_parabolic_proj k m j n
          obtain ⟨-, hv, hθ⟩ := GlobalTheory.T.parabolic_proj_unipotent_character_compat k ψ m j u hh
          refine Submodule.subset_span ⟨u, v ⊗ₜ w', ?_⟩
          have e2 : (⟨_, hv⟩ : MirUin k (j + 1)) = n := Subtype.ext (congrArg Prod.snd e)
          rw [e2] at hθ
          show _ = extTensor a b (gpProj k m (j + 1) ⟨u, hh⟩) (v ⊗ₜ w') - _
          rw [e, hθ, extTensor_tmul, TensorProduct.tmul_sub, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
          simp
    · intro hw
      induction hw using Submodule.span_induction with
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
      | smul c x _ hx => rw [map_smul, hx, smul_zero]
      | mem x hx =>
        obtain ⟨u, y, rfl⟩ := hx
        obtain ⟨e1, hv, hθ⟩ := GlobalTheory.T.parabolic_proj_unipotent_character_compat k ψ m j u (hUH u.2)
        induction y using TensorProduct.induction_on with
        | zero => simp
        | add x y hx hy =>
          have := congrArg₂ (· + ·) hx hy
          simp only [add_zero, ← map_add] at this
          rw [← this]
          congr 1
          simp only [map_add, smul_add]
          abel
        | tmul v w =>
          show q (extTensor a b (gpProj k m (j + 1) ⟨u, hUH u.2⟩) (v ⊗ₜ w) - _) = 0
          rw [extTensor_tmul, e1, ← hθ, map_one, Module.End.one_apply, map_sub, map_smul]
          simp only [q, LinearMap.lTensor_tmul]
          rw [← TensorProduct.tmul_smul, ← TensorProduct.tmul_sub, ← map_smul, ← map_sub]
          have : (twKer b (MirUin k (j + 1)) (mirChar k ψ j)).mkQ
              (b (gpProj k m (j + 1) ⟨u, hUH u.2⟩).2 w - (mirChar k ψ j ⟨_, hv⟩ : ℂ) • w) = 0 := by
            rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
            exact Submodule.subset_span ⟨⟨_, hv⟩, w, rfl⟩
          rw [this, TensorProduct.tmul_zero]
  refine coinv_cInd (MirabolicParabolic k m (j + 1)) (MirUin k (m + (j + 1))) hUH (GlobalTheory.T.mirabolic_unipotent_normal k _) (mirChar k ψ (m + j))
    (embedding₂ k (m + j)) (GlobalTheory.T.continuous_mirabolic_embedding k _) (levi_stab ψ (m + j)) (MirabolicParabolic k m j) (GlobalTheory.T.mem_parabolic_iff_mem_embedded k m j)
    ((extTensor a b).comp (gpProj k m (j + 1))) hsm ((extTensor a (phiMinus k ψ b)).comp (gpProj k m j)) q
    hqs hq hker ?_ (GlobalTheory.T.isClosed_parabolic_mul_embedded_mirabolic k m j) (GlobalTheory.T.embedded_small_neighbourhood_factor k m j) (GlobalTheory.CompanionTheory.BZMirOnto.exists_compactOpen k _) ?_
  · intro g
    rcases GlobalTheory.T.mirabolic_double_coset_dichotomy k ψ hψ1 m j g with h | ⟨u, hx, h1, h2⟩
    · exact Or.inl h
    · refine Or.inr ⟨u, hx, fun w => ?_, h2⟩
      simp [h1]
  · obtain ⟨K, hKo, hKc, -⟩ := GlobalTheory.CompanionTheory.BZMirOnto.exists_compactOpen k (m + j) Set.univ Filter.univ_mem
    exact ⟨K, hKo.mem_nhds (one_mem K), hKc⟩
end GlobalTheory.CompanionTheory.LeibPhi
