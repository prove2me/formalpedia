-- Prove2me | solution 2 for GlobalTheory.exists_normal_localization_chart_centred
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:35:44.315687+00:00
-- url     : https://prove2.me/submissions/b96218ab-1c7b-4b5d-a293-1c5d1112204f

import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_94.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteIntegralClosureOfEssFiniteTypeIntDomain
import Definitions.hex_e4.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteTypeValuationCenterStatement
import Definitions.hex_47.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNormalFiniteTypeOverStatement
import Definitions.hex_ab.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalDomainValuationCenterStatement
import Definitions.hex_bc.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalDomainValuationDominated
import Theorems.hex_a4.hex_8f.Thm_GlobalTheory_valuation_le_one_of_isIntegral_subalgebra
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_6b.hex_c4.Thm_GlobalTheory_T_exists_finite_type_valuation_center
import Theorems.hex_92.hex_c2.Thm_GlobalTheory_T_exists_local_domain_valuation_center
import Theorems.hex_1c.hex_15.Thm_GlobalTheory_T_exists_normal_finite_type_over


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal TensorProduct
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (A B k : Type) [CommRing A] [IsLocalRing A] [Algebra.EssFiniteType ℤ A] [CommRing B] [IsDomain B] [IsLocalRing B] [IsIntegrallyClosed B] [Algebra A B] [Algebra.EssFiniteType A B] [Field k] (φ : B →+* k) (V : ValuationSubring k), RingHom.ker φ = maximalIdeal B → (∀ a : A, V.valuation (φ (algebraMap A B a)) ≤ 1) → (∀ a ∈ maximalIdeal A, V.valuation (φ (algebraMap A B a)) < 1) → ∃ (D : Type) (_ : CommRing D) (_ : IsDomain D) (_ : IsLocalRing D) (_ : Algebra A D) (ι : D →ₐ[A] B), IsIntegrallyClosed D ∧ Algebra.EssFiniteType A D ∧ Function.Injective ι ∧ (∀ d, V.valuation (φ (ι d)) ≤ 1) ∧ (∀ d ∈ maximalIdeal D, V.valuation (φ (ι d)) < 1) ∧ ∀ b : B, ∃ a s : D, IsUnit (ι s) ∧ ι s * b = ι a := by
  intro A B k _ _ _ _ _ _ _ _ _ _ φ V hker hA _
  obtain ⟨C, hCft, hCv, hCfrac⟩ := GlobalTheory.T.exists_finite_type_valuation_center A B k φ V hker hA
  obtain ⟨C', hle, hft', hic', hint⟩ := GlobalTheory.T.exists_normal_finite_type_over A B C hCft (fun b => by
    obtain ⟨a, ha, s, hs, hu, he⟩ := hCfrac b
    exact ⟨a, ha, s, hs, hu.ne_zero, he⟩)
  have hv' : ∀ c ∈ C', V.valuation (φ c) ≤ 1 := fun c hc =>
    valuation_le_one_of_isIntegral_subalgebra A B k φ V C hCv c (hint c hc)
  exact GlobalTheory.T.exists_local_domain_valuation_center A B k φ V C' hker hft' hic' hv' (fun b => by
    obtain ⟨a, ha, s, hs, hu, he⟩ := hCfrac b
    exact ⟨a, hle ha, s, hle hs, hu, he⟩)
end GlobalTheory
