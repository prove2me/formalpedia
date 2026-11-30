-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.abstract_projector_statements_hold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:51:24.495131+00:00
-- url     : https://prove2.me/submissions/9a2f9629-6d97-411f-b604-c9ec4a620ce2

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_65.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionConvolutionIdentity
import Theorems.hex_13.hex_df.Thm_P2M_Formalism_MainNotions_BridgeLemma_rep_one_apply__82eee66578c4
import Theorems.hex_d8.hex_34.Thm_Formalism_MainNotions_BridgeLemma_sigma_finite_of_integrable_positive
import Theorems.hex_05.hex_da.Thm_Formalism_MainNotions_BridgeLemma_inv_invariant_of_bi_invariant
import Theorems.hex_32.hex_36.Thm_Formalism_MainNotions_BridgeLemma_continuous_inner_rep_apply
import Theorems.hex_da.hex_13.Thm_Formalism_MainNotions_BridgeLemma_schur_relation_polarized
import Theorems.hex_f1.hex_f0.Thm_Formalism_MainNotions_BridgeLemma_spherical_function_apply
import Theorems.hex_2e.hex_c6.Thm_Formalism_MainNotions_BridgeLemma_spherical_function_continuous
import Theorems.hex_6f.hex_26.Thm_Formalism_MainNotions_BridgeLemma_spherical_function_integrable
import Theorems.hex_d5.hex_1b.Thm_Formalism_MainNotions_BridgeLemma_spherical_function_star_eq
import Theorems.hex_61.hex_0a.Thm_Formalism_MainNotions_BridgeLemma_spherical_function_convolution_identity
import Theorems.hex_52.hex_98.Thm_Formalism_MainNotions_BridgeLemma_convolution_operator_exists
import Theorems.hex_de.hex_64.Thm_Formalism_MainNotions_BridgeLemma_convolution_operator_symmetric
import Theorems.hex_a8.hex_b7.Thm_Formalism_MainNotions_BridgeLemma_convolution_operator_sandwich_eq
import Theorems.hex_9e.hex_27.Thm_Formalism_MainNotions_BridgeLemma_cyclic_of_schur_relation
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_78.hex_21.Thm_Formalism_HermitianLatticeCounting_Final_S7_coeffIso
import Theorems.hex_34.hex_cb.Thm_Formalism_HermitianLatticeCounting_Final_S7_projCoeff
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_32.hex_e8.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_pow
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
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory
open scoped InnerProductSpace ComplexOrder ENNReal
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (D : Formalism.BasicNotions.D7) : Formalism.MainNotions.PlaceDegreeData.AbstractGroupProjectorExists D := by
  intro G _ _ _ _ _ _ μ _ _ H _ _ _ σ hU hc d hd hS w hw hm
  have hS' : SchurOrthogonalityRelation μ σ d := hS
  have hww : ⟪w, w⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hw]; simp
  have hfc : Continuous fun g => ‖⟪w, σ g w⟫_ℂ‖ ^ 2 := (continuous_inner_rep_apply σ hc w w).norm.pow 2
  have hf1 : (0 : ℝ) < ‖⟪w, σ 1 w⟫_ℂ‖ ^ 2 := by rw [rep_one_apply', hww]; simp
  have : SigmaFinite μ := sigma_finite_of_integrable_positive μ _ hfc (hS w w).1 hf1
  have : μ.IsInvInvariant := inv_invariant_of_bi_invariant μ _ hfc (hS w w).1 hf1
  have hφc := spherical_function_continuous d σ hc w
  have hφi := spherical_function_integrable μ d σ w hm
  have hA := spherical_function_star_eq d σ hU w
  have hB := spherical_function_convolution_identity μ d hd σ hU hc hS' w
  have hcyc := cyclic_of_schur_relation μ d hd σ hS' w hw
  refine ⟨hA, hB, ?_⟩
  intro Hp _ _ _ π hUp hcp
  refine ⟨convolution_operator_exists μ _ hφc hφi π hUp hcp, fun P hP => ?_⟩
  have hsym := convolution_operator_symmetric μ _ hA π hUp P hP
  have hPxP := convolution_operator_sandwich_eq μ _ hφc hφi (fun x => ⟪w, σ x w⟫_ℂ) hB π hUp hcp P hP
  have hidem : ∀ y, P (P y) = P y := by
    intro y
    have h1 := DFunLike.congr_fun (hPxP 1) y
    simp only [ContinuousLinearMap.comp_apply, rep_one_apply', hww, one_smul] at h1
    exact h1
  have hfix : ∀ v ∈ LinearMap.range (P : Hp →ₗ[ℂ] Hp), P v = v := by
    rintro _ ⟨y, rfl⟩
    exact hidem y
  have key : ∀ v ∈ LinearMap.range (P : Hp →ₗ[ℂ] Hp), ‖v‖ = 1 →
      (∀ g : G, ⟪v, π g v⟫_ℂ = ⟪w, σ g w⟫_ℂ) ∧
      ∃ io : H →ₗᵢ[ℂ] Hp, io w = v ∧ ∀ (g : G) (u : H), io (σ g u) = π g (io u) := by
    intro v hv hn
    have hco : ∀ g : G, ⟪v, π g v⟫_ℂ = ⟪w, σ g w⟫_ℂ :=
      Formalism.HermitianLatticeCounting.Final.S7.projCoeff G Hp (fun g => π g) P (fun x => ⟪w, σ x w⟫_ℂ) hsym hPxP v (hfix v hv) hn
    obtain ⟨J, hJ1, hJ2, _⟩ := Formalism.HermitianLatticeCounting.Final.S7.coeffIso G Hp H π σ hUp hU v w hco hcyc
    exact ⟨hco, J, hJ1, hJ2⟩
  refine ⟨⟨?_, ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2 hsym⟩, hPxP, key, ?_⟩
  · ext y
    exact hidem y
  · ext v
    constructor
    · intro hv
      by_cases h0 : v = 0
      · exact ⟨0, fun g => by simp, by simp [h0]⟩
      · have hn : (‖v‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.2 h0)
        have hv' : ((‖v‖ : ℂ)⁻¹) • v ∈ LinearMap.range (P : Hp →ₗ[ℂ] Hp) := Submodule.smul_mem _ _ hv
        have hn' : ‖((‖v‖ : ℂ)⁻¹) • v‖ = 1 := by
          rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
        obtain ⟨_, J, hJ1, hJ2⟩ := key _ hv' hn'
        refine ⟨(‖v‖ : ℂ) • J.toContinuousLinearMap, fun g => ?_, ?_⟩
        · ext u
          show (‖v‖ : ℂ) • J (σ g u) = π g ((‖v‖ : ℂ) • J u)
          rw [hJ2, map_smul]
        · show v = (‖v‖ : ℂ) • J w
          rw [hJ1, smul_smul, mul_inv_cancel₀ hn, one_smul]
    · rintro ⟨io, hio, rfl⟩
      refine ⟨io w, ?_⟩
      show P (io w) = io w
      refine ext_inner_left ℂ fun x => ?_
      rw [hP.2]
      have e : (fun g => Formalism.MainNotions.PlaceDegreeData.phA d σ w g * ⟪x, π g (io w)⟫_ℂ) =
          fun g => (d : ℂ) * (⟪ContinuousLinearMap.adjoint io x, σ g w⟫_ℂ * (starRingEnd ℂ) ⟪w, σ g w⟫_ℂ) := by
        funext g
        have h1 : π g (io w) = io (σ g w) := (DFunLike.congr_fun (hio g) w).symm
        rw [h1, ContinuousLinearMap.adjoint_inner_left, spherical_function_apply]
        ring
      rw [e, integral_const_mul, schur_relation_polarized μ σ hc d hS', hww, ContinuousLinearMap.adjoint_inner_left]
      have : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
      field_simp
end Formalism.MainNotions.BridgeLemma
