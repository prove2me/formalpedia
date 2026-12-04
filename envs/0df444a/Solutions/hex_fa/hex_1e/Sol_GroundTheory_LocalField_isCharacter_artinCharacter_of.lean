-- Prove2me | solution 1 for GroundTheory.LocalField.isCharacter_artinCharacter_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:37:01.018613+00:00
-- url     : https://prove2.me/submissions/a4824fe8-ee04-4694-9177-9a0cb72e1eb7

import Mathlib
import Definitions.hex_bf.hex_8e.Def_GroundTheory_LocalFields_ArtinConductorIrreducible
import Definitions.hex_21.hex_54.Def_GroundTheory_LocalFields_ArtinConductorDiscriminant
import Definitions.hex_3c.hex_5d.Def_GroundTheory_LocalFields_BrauerInduction
import Definitions.hex_86.hex_23.Def_GroundTheory_LocalFields_ArtinConductorBrauer
import Theorems.hex_9c.hex_c4.Thm_GroundTheory_LocalField_IsCharacter_comp_inv
import Theorems.hex_a1.hex_56.Thm_GroundTheory_LocalField_exists_nat_artinConductor_of_mem_spanZ
import Theorems.hex_d6.hex_9a.Thm_GroundTheory_LocalField_isClassFun_artinCharacter
import Theorems.hex_dc.hex_e0.Thm_GroundTheory_LocalField_charInner_artinCharacter
import Theorems.hex_37.hex_be.Thm_GroundTheory_LocalField_IsIrrCharacter_isCharacter
import Theorems.hex_f2.hex_eb.Thm_GroundTheory_LocalField_artinConductor_eq_charArtinConductor
import Theorems.hex_5d.hex_11.Thm_GroundTheory_LocalField_isCharacter_character
import Theorems.hex_66.hex_22.Thm_GroundTheory_LocalField_isCharacter_iff
import Theorems.hex_f8.hex_d6.Thm_GroundTheory_LocalField_mem_irrChars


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
    IsCharacter (fun σ : L ≃ₐ[K] L ↦ (artinCharacter K L σ : ℂ)) := by
  rw [isCharacter_iff]
  refine ⟨isClassFun_artinCharacter, fun ψ hψ ↦ ?_⟩
  obtain ⟨W, _, _, _, σ, hσ⟩ := (mem_irrChars.mp hψ).isCharacter.comp_inv
  obtain ⟨n, hn⟩ := exists_nat_artinConductor_of_mem_spanZ σ (hB _ (isCharacter_character σ))
  refine ⟨n, ?_⟩
  rw [charInner_artinCharacter, ← hσ, ← artinConductor_eq_charArtinConductor, hn]
  push_cast
  rfl
end GroundTheory.LocalField
