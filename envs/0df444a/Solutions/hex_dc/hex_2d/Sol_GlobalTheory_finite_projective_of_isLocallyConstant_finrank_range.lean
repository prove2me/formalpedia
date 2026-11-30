-- Prove2me | solution 1 for GlobalTheory.finite_projective_of_isLocallyConstant_finrank_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:53:37.356429+00:00
-- url     : https://prove2.me/submissions/2060552a-0343-407e-b087-15875aa191b5

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_dc.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ProjectiveOfIsLocallyConstantFinrankFiber
import Definitions.hex_a7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjectiveCokerOfIsLocallyConstantFinrankRange
import Theorems.hex_4f.hex_d2.Thm_GlobalTheory_projective_coker_of_isLocallyConstant_finrank_range
import Theorems.hex_89.hex_b1.Thm_GlobalTheory_exists_comp_comp_eq_of_isLocallyConstant_finrank_range
import Theorems.hex_78.hex_cb.Thm_GlobalTheory_exists_retraction_range_of_generalizedInverse
import Theorems.hex_d7.hex_c8.Thm_GlobalTheory_exists_retraction_ker_of_generalizedInverse
import Theorems.hex_ad.hex_76.Thm_GlobalTheory_lTensor_subtype_injective_of_retraction
import Theorems.hex_bf.hex_ae.Thm_GlobalTheory_baseChange_ker_of_comp_comp_eq
import Theorems.hex_f0.hex_56.Thm_GlobalTheory_finrank_baseChange_eq_of_injective
import Theorems.hex_d4.hex_df.Thm_GlobalTheory_Semicont_tensorKer_bijective_of_comp_comp_eq
import Theorems.hex_55.hex_2c.Thm_GlobalTheory_baseChange_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct Module Function Filter Topology
open GlobalTheory
open Semicont
variable {R : Type*} [CommRing R] {E F : Type*} [AddCommGroup E] [Module R E]
  [AddCommGroup F] [Module R F]
universe u v
namespace GlobalTheory
theorem _root_.solution [IsReduced R]
    [Module.Finite R E] [Module.Projective R E] [Module.Finite R F] [Module.Projective R F]
    (φ : E →ₗ[R] F)
    (h : IsLocallyConstant fun p : PrimeSpectrum R => finrank p.asIdeal.ResidueField
      (LinearMap.range (φ.baseChange p.asIdeal.ResidueField))) :
    (Module.Finite R (LinearMap.range φ) ∧ Module.Projective R (LinearMap.range φ)) ∧
    (Module.Finite R (LinearMap.ker φ) ∧ Module.Projective R (LinearMap.ker φ)) ∧
    (Module.Finite R (F ⧸ LinearMap.range φ) ∧ Module.Projective R (F ⧸ LinearMap.range φ)) ∧
    (∃ P : Submodule R E, IsCompl (LinearMap.ker φ) P) ∧
    (∃ Q : Submodule R F, IsCompl (LinearMap.range φ) Q) ∧
    (∀ p : PrimeSpectrum R, Module.rankAtStalk (LinearMap.range φ) p =
      finrank p.asIdeal.ResidueField (LinearMap.range (φ.baseChange p.asIdeal.ResidueField))) ∧
    (∀ p : PrimeSpectrum R, Module.rankAtStalk (LinearMap.ker φ) p =
      finrank p.asIdeal.ResidueField (LinearMap.ker (φ.baseChange p.asIdeal.ResidueField))) ∧
    (∀ (S : Type u) (N : Type v) [CommRing S] [Algebra R S] [AddCommGroup N] [Module R N]
      [Module S N] [IsScalarTower R S N], Bijective (LinearMap.tensorKer S N φ) ∧
        Injective ((LinearMap.range φ).subtype.lTensor N)) ∧
    ∀ (S : Type u) [CommRing S] [Algebra R S],
      (LinearMap.ker φ).baseChange S = LinearMap.ker (φ.baseChange S) ∧
        Injective ((LinearMap.ker φ).subtype.baseChange S) := by
  obtain ⟨s, hs⟩ := exists_comp_comp_eq_of_isLocallyConstant_finrank_range φ h
  obtain ⟨r, hr⟩ := exists_retraction_range_of_generalizedInverse φ s hs
  obtain ⟨t, ht⟩ := exists_retraction_ker_of_generalizedInverse φ s hs
  have h1 : Module.Projective R (LinearMap.range φ) := Module.Projective.of_split _ r hr
  have h2 : Module.Finite R (LinearMap.ker φ) := Module.Finite.of_surjective t
    (RightInverse.surjective (g := (LinearMap.ker φ).subtype) (LinearMap.congr_fun ht))
  have h3 : Module.Projective R (LinearMap.ker φ) := Module.Projective.of_split _ t ht
  refine ⟨⟨inferInstance, h1⟩, ⟨h2, h3⟩,
    ⟨inferInstance, projective_coker_of_isLocallyConstant_finrank_range φ h⟩,
    ⟨_, LinearMap.isCompl_of_proj (LinearMap.congr_fun ht)⟩,
    ⟨_, LinearMap.isCompl_of_proj (LinearMap.congr_fun hr)⟩, fun p => ?_, fun p => ?_,
    fun S N _ _ _ _ _ _ => ⟨tensorKer_bijective_of_comp_comp_eq S N φ s hs,
      lTensor_subtype_injective_of_retraction _ r hr N⟩,
    fun S _ _ => ⟨baseChange_ker_of_comp_comp_eq φ s hs S,
      lTensor_subtype_injective_of_retraction _ t ht S⟩⟩
  · rw [Module.rankAtStalk_eq, ← baseChange_range]
    exact finrank_baseChange_eq_of_injective _ _ (lTensor_subtype_injective_of_retraction _ r hr _)
  · rw [Module.rankAtStalk_eq, ← baseChange_ker_of_comp_comp_eq φ s hs]
    exact finrank_baseChange_eq_of_injective _ _ (lTensor_subtype_injective_of_retraction _ t ht _)
end GlobalTheory
