-- Prove2me | solution 1 for GroundTheory.LocalField.isCharacter_swanCharacter_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:54:59.99495+00:00
-- url     : https://prove2.me/submissions/efe39d31-3dcb-44f3-bf38-010657f61c05

import Mathlib
import Definitions.hex_bf.hex_8e.Def_GroundTheory_LocalFields_ArtinConductorIrreducible
import Definitions.hex_21.hex_54.Def_GroundTheory_LocalFields_ArtinConductorDiscriminant
import Definitions.hex_3c.hex_5d.Def_GroundTheory_LocalFields_BrauerInduction
import Definitions.hex_86.hex_23.Def_GroundTheory_LocalFields_ArtinConductorBrauer
import Theorems.hex_9c.hex_c4.Thm_GroundTheory_LocalField_IsCharacter_comp_inv
import Theorems.hex_a1.hex_56.Thm_GroundTheory_LocalField_exists_nat_artinConductor_of_mem_spanZ
import Theorems.hex_14.hex_1a.Thm_GroundTheory_LocalField_isClassFun_swanCharacter
import Theorems.hex_37.hex_8d.Thm_GroundTheory_LocalField_charInner_swanCharacter
import Theorems.hex_37.hex_be.Thm_GroundTheory_LocalField_IsIrrCharacter_isCharacter
import Theorems.hex_32.hex_3b.Thm_GroundTheory_LocalField_exists_nat_swanConductor_eq_of_artinConductor_eq
import Theorems.hex_5d.hex_11.Thm_GroundTheory_LocalField_isCharacter_character
import Theorems.hex_66.hex_22.Thm_GroundTheory_LocalField_isCharacter_iff
import Theorems.hex_f8.hex_d6.Thm_GroundTheory_LocalField_mem_irrChars
import Theorems.hex_ab.hex_c3.Thm_GroundTheory_LocalField_swanConductor_eq_charSwanConductor


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel Module Representation
open scoped Classical
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
variable [IsGalois K L]
variable {E : Subgroup (L ≃ₐ[K] L) → Prop}
namespace GroundTheory.LocalField
theorem _root_.solution (hB : ∀ χ : (L ≃ₐ[K] L) → ℂ, IsCharacter χ → χ ∈ spanZ E) :
    IsCharacter (fun σ : L ≃ₐ[K] L ↦ (swanCharacter K L σ : ℂ)) := by
  rw [isCharacter_iff]
  refine ⟨isClassFun_swanCharacter, fun ψ hψ ↦ ?_⟩
  obtain ⟨W, _, _, _, σ, hσ⟩ := (mem_irrChars.mp hψ).isCharacter.comp_inv
  obtain ⟨n, hn⟩ := exists_nat_artinConductor_of_mem_spanZ σ (hB _ (isCharacter_character σ))
  obtain ⟨k, hk⟩ := exists_nat_swanConductor_eq_of_artinConductor_eq σ hn
  refine ⟨k, ?_⟩
  rw [charInner_swanCharacter, ← hσ, ← swanConductor_eq_charSwanConductor, hk]
  push_cast
  rfl
end GroundTheory.LocalField
