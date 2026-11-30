-- Prove2me | solution 1 for GlobalTheory.SmoothForms.zfin_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:39:36.552646+00:00
-- url     : https://prove2.me/submissions/08baa8d0-0411-44b3-9a58-cd3318b1ae7a

import Mathlib
import Definitions.hex_6d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_DenomBound
import Definitions.hex_0a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PolarConjTranspose
import Definitions.hex_cb.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HasSmoothLogNearOneOfIsUnitaryLieExpDataStatement
import Definitions.hex_b6.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SmoothInExponentialCoordsIffFirstSecondKindStatement
import Definitions.hex_61.hex_86.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CommutingAlgebrasFiniteSpanStatement
import Definitions.hex_d8.hex_23.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryLieGeneratorsRepStatement
import Definitions.hex_fb.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsEnvelopingAlgHomUnitaryLieAlgebraStatement
import Definitions.hex_50.hex_be.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EnvelopingMapSurjectiveStatement
import Definitions.hex_09.hex_73.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AdelicUnitaryRealPointsStructureRealPlacesStatement
import Definitions.hex_09.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryAdelicHeightCosetLeNormInfPowStatement
import Definitions.hex_2b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NormInfSubmultiplicativeLeAdelicHeightStatement
import Definitions.hex_81.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryLatticeDenominatorHeightBoundProofStatement
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsFiniteCosetsAdelicUnitaryBoundedDenominatoStatement
import Definitions.hex_9f.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_UnitaryReductionPolynomialHeightBoundStatement
import Definitions.hex_40.hex_13.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OrthogonalAnisotropicFrameBoundedCMStatement
import Definitions.hex_fd.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ShortLatticeVectorBoundedSizeOfOrthogonalFrameStatement
import Definitions.hex_ab.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_AnisotropicFiniteLengthsOfShortLatticeVectorStatement
import Definitions.hex_9a.hex_86.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OrthogonalFrameOfAnisotropicFiniteLengthsStatement
import Definitions.hex_20.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSigmaList
import Theorems.hex_e8.hex_e0.Thm_GlobalTheory_SmoothForms_envDer_eq
import Theorems.hex_6e.hex_0b.Thm_GlobalTheory_SmoothForms_envRep_comm
import Theorems.hex_89.hex_f7.Thm_GlobalTheory_SmoothForms_exists_gelf
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_da.hex_7c.Thm_GlobalTheory_T_commuting_algebras_finite_span
import Theorems.hex_e5.hex_66.Thm_GlobalTheory_T_enveloping_map_surjective
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies Matrix
open scoped TensorProduct ContDiff
open GlobalTheory GlobalTheory.SmoothForms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance 100] LieRing.ofAssociativeRing
variable {D : D7}
variable (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ))
variable {θ} {V : HSp D}
namespace GlobalTheory.SmoothForms
theorem _root_.solution (R : RealPoints θ V) {φ : GA D V → ℂ} (hφ : IsSmoothInf V (expInf θ V) φ) :
    (∃ W : Submodule ℂ (GA D V → ℂ), FiniteDimensional ℂ W ∧ φ ∈ W ∧ ∀ τ k, ∀ f ∈ W, gelf θ V τ k f ∈ W) ↔
      ∀ τ, IsZFiniteAt V (expInf θ V) τ φ := by
  choose c hc hg using exists_gelf R
  let ψ : SmF θ V := ⟨φ, hφ⟩
  constructor
  · rintro ⟨W, hW, hm, hs⟩ τ
    have key : ∀ z ∈ Algebra.adjoin ℂ (Set.range (c τ)), ∀ f : SmF θ V, f.1 ∈ W → (envRep R τ z f).1 ∈ W := by
      intro z hz
      induction hz using Algebra.adjoin_induction with
      | mem x hx => obtain ⟨k, rfl⟩ := hx; intro f hf; rw [← hg]; exact hs τ k _ hf
      | algebraMap r => intro f hf; rw [AlgHom.commutes]; exact W.smul_mem r hf
      | add x y _ _ hx hy => intro f hf; rw [map_add]; exact add_mem (hx f hf) (hy f hf)
      | mul x y _ _ hx hy => intro f hf; rw [map_mul]; exact hx _ (hy f hf)
    refine Submodule.finiteDimensional_of_le (S₂ := W) (Submodule.span_le.2 ?_)
    rintro _ ⟨w, hw, rfl⟩
    rw [show φ = ψ.1 from rfl, envDer_eq R]
    exact key _ (hc τ ▸ hw) ψ hm
  · intro h
    obtain ⟨W, hW, hm, hs⟩ := GlobalTheory.T.commuting_algebras_finite_span (SmF θ V) D.what₂.Tau
      (fun τ => (Subalgebra.center ℂ (EnvAt V τ)).map (envRep R τ))
      (by
        rintro τ τ' hne _ ⟨u, -, rfl⟩ _ ⟨u', -, rfl⟩
        exact envRep_comm R hne u u') ψ
      (fun τ => by
        have := h τ
        unfold IsZFiniteAt at this
        refine FiniteDimensional.of_injective ((SmF θ V).subtype.restrict (q := Submodule.span ℂ {ψ : GA D V → ℂ |
          ∃ w : List (LieAt V τ) →₀ ℂ, envOf V τ w ∈ Subalgebra.center ℂ (EnvAt V τ) ∧
            ψ = envDer V (expInf θ V) τ w φ}) fun x hx => ?_) fun x y hxy => ?_
        · refine Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap (SmF θ V).subtype _)).2 ?_ hx)
          rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
          obtain ⟨w, rfl⟩ := GlobalTheory.T.enveloping_map_surjective D V τ u
          exact Submodule.subset_span ⟨w, hu, (envDer_eq R τ w ψ).symm⟩
        · have h' := congrArg Subtype.val hxy
          exact Subtype.ext (Subtype.ext h'))
    refine ⟨W.map (SmF θ V).subtype, inferInstance, ⟨ψ, hm, rfl⟩, ?_⟩
    rintro τ k _ ⟨f, hf, rfl⟩
    refine ⟨_, hs τ _ ⟨c τ k, ?_, rfl⟩ f hf, (hg τ k f).symm⟩
    rw [hc]
    exact Algebra.subset_adjoin ⟨k, rfl⟩
end GlobalTheory.SmoothForms
