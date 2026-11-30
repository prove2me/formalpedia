-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealCountG.InjG.exists_hw_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:17:06.74272+00:00
-- url     : https://prove2.me/submissions/cb2c70ca-0ffd-47f5-a83b-95b93a1d7425

import Mathlib
import Definitions.hex_ec.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_HighestVectorsRegularLine
import Definitions.hex_9d.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WtRInjective
import Definitions.hex_da.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumMemOfStable
import Definitions.hex_21.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryEuclideanModelStatement
import Definitions.hex_d9.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvariantIntertwinesDualStatement
import Definitions.hex_74.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteWeightsInvariantHom
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_ab.hex_67.Thm_GlobalTheory_CompanionTheory_RealCount_InjHw_entry_mem
import Theorems.hex_82.hex_0e.Thm_GlobalTheory_CompanionTheory_RealCount_InjHw_gl_kF
import Theorems.hex_27.hex_86.Thm_GlobalTheory_CompanionTheory_RealCount_InjHw_jt_indep
import Theorems.hex_c8.hex_bf.Thm_GlobalTheory_CompanionTheory_RealCount_InjHw_mem_jt
import Theorems.hex_49.hex_6b.Thm_GlobalTheory_CompanionTheory_RealCount_InjHw_weight_of_torus
import Theorems.hex_91.hex_b1.Thm_GlobalTheory_CompanionTheory_RealCount_InjHw_weight_shift
import Theorems.hex_74.hex_3b.Thm_GlobalTheory_CompanionTheory_RealCount_InjHw_wtC_injective
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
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
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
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
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCountG
open GlobalTheory.CompanionTheory.RealCount.InjHw
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCountG GlobalTheory.CompanionTheory.RealCountG.InjG
variable {n : ℕ}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
namespace GlobalTheory.CompanionTheory.RealCountG.InjG
theorem _root_.solution (E1 E2 : Fin n → Fin n → Module.End ℂ V)
    (σ : Matrix.unitaryGroup (Fin n) ℂ →* (V →ₗ[ℂ] V)) (hP : IsPair E1 E2) (hK : IsDerivK σ (kF E1 E2))
    (E : KMod n) (htop : (⨆ μ, wtDual E μ) = ⊤) (t : (E.V →L[ℂ] ℂ) →ₗ[ℂ] V) (ht : t ∈ invA σ E) (ht0 : t ≠ 0) :
    ∃ (μ : Fin n → ℤ) (ξ : E.V →L[ℂ] ℂ), ξ ∈ wtDual E μ ∧ t ξ ≠ 0 ∧ t ξ ∈ hwSp E1 E2 (wtR μ) := by
  have hg := gl_kF hP
  have hfd : FiniteDimensional ℂ (LinearMap.range t) := inferInstance
  have hσ : ∀ k, ∀ w ∈ LinearMap.range t, σ k w ∈ LinearMap.range t := by
    rintro k _ ⟨ξ, rfl⟩
    exact ⟨_, ht k ξ⟩
  have hst : ∀ a b, ∀ w ∈ LinearMap.range t, kF E1 E2 a b w ∈ LinearMap.range t :=
    fun a b w hw => entry_mem hK _ hσ a b hw
  have hwt : ∀ μ, ∀ ξ ∈ wtDual E μ, ∀ a, kF E1 E2 a a (t ξ) = ((μ a : ℝ) : ℂ) • t ξ := by
    intro μ ξ hξ a
    refine weight_of_torus hK μ (fun k z hk => ?_) a
    rw [← ht k ξ, hξ k z hk, map_smul]
  let W : Set (Fin n → ℤ) := {μ | ∃ ξ ∈ wtDual E μ, t ξ ≠ 0}
  have hWfin : W.Finite := by
    have hfa : ∀ a, Set.Finite {m : ℤ |
        Module.End.HasEigenvalue (((kF E1 E2 a a).restrict (hst a a) : Module.End ℂ (LinearMap.range t)))
          ((m : ℝ) : ℂ)} := fun a =>
      (Module.End.finite_hasEigenvalue _).preimage
        (Function.Injective.injOn (fun x y h => by simpa using h))
    refine (Set.Finite.pi' hfa).subset ?_
    rintro μ ⟨ξ, hξ, h0⟩ a
    exact Module.End.hasEigenvalue_of_hasEigenvector (x := ⟨t ξ, ⟨ξ, rfl⟩⟩)
      ⟨Module.End.mem_eigenspace_iff.2 (Subtype.ext (hwt μ ξ hξ a)), fun h => h0 (congrArg Subtype.val h)⟩
  have hWne : W.Nonempty := by
    by_contra hne
    apply ht0
    have hall : ∀ μ, wtDual E μ ≤ LinearMap.ker t := by
      intro μ ξ hξ
      by_contra h
      exact hne ⟨μ, ξ, hξ, h⟩
    exact LinearMap.ker_eq_top.1 (top_le_iff.1 (htop ▸ iSup_le hall))
  obtain ⟨μ, hμ, hmax⟩ := hWfin.toFinset.exists_max_image (fun ν => toLex ν) (by simpa using hWne)
  obtain ⟨ξ, hξ, hv⟩ := hWfin.mem_toFinset.1 hμ
  have key : ∀ a b : Fin n, a < b → kF E1 E2 a b (t ξ) = 0 := by
    intro a b hab
    let μ' : Fin n → ℤ := fun c => μ c + (if c = a then 1 else 0) - (if c = b then 1 else 0)
    have hlt : toLex μ < toLex μ' := by
      refine ⟨a, fun j hj => ?_, ?_⟩
      · have h1 : j ≠ a := ne_of_lt hj
        have h2 : j ≠ b := ne_of_lt (lt_trans hj hab)
        show μ j = μ j + (if j = a then 1 else 0) - (if j = b then 1 else 0)
        simp [h1, h2]
      · show μ a < μ a + (if a = a then 1 else 0) - (if a = b then 1 else 0)
        simp [ne_of_lt hab]
    have hnot : μ' ∉ W := fun h => not_le.2 hlt (hmax μ' (hWfin.mem_toFinset.2 h))
    have hw' : kF E1 E2 a b (t ξ) ∈ jt (kF E1 E2) (wtC μ') :=
      mem_jt fun c => weight_shift hg μ (hwt μ ξ hξ) (ne_of_lt hab) c
    have hR : LinearMap.range t ≤ ⨆ (j) (_ : j ≠ wtC μ'), jt (kF E1 E2) j := by
      rw [LinearMap.range_eq_map, ← htop, Submodule.map_iSup]
      refine iSup_le fun ν => ?_
      rintro _ ⟨ζ, hζ, rfl⟩
      by_cases hν : ν = μ'
      · have h0 : t ζ = 0 := by
          by_contra h
          exact hnot ⟨ζ, hν ▸ hζ, h⟩
        rw [h0]
        exact zero_mem _
      · exact Submodule.mem_iSup_of_mem (wtC ν) (Submodule.mem_iSup_of_mem
          (fun h => hν (wtC_injective h)) (mem_jt fun c => hwt ν ζ hζ c))
    exact Submodule.disjoint_def.1 (jt_indep hg (wtC μ')) _ hw' (hR (hst a b _ ⟨ξ, rfl⟩))
  exact ⟨μ, ξ, hξ, hv, fun a => hwt μ ξ hξ a, fun a b hab _ => key a b hab⟩
end GlobalTheory.CompanionTheory.RealCountG.InjG
