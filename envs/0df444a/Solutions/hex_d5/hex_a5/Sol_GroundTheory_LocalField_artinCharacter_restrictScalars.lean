-- Prove2me | solution 1 for GroundTheory.LocalField.artinCharacter_restrictScalars
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:32:10.42796+00:00
-- url     : https://prove2.me/submissions/357a92e5-8d47-47cb-b151-fba0a098779e

import Mathlib
import Definitions.hex_c1.hex_b6.Def_GroundTheory_LocalFields_ArtinConductor
import Definitions.hex_db.hex_8c.Def_GroundTheory_LocalFields_ConductorTransport
import Definitions.hex_59.hex_2f.Def_GroundTheory_LocalFields_ArtinConductorInduced
import Theorems.hex_bf.hex_10.Thm_GroundTheory_LocalField_artinCharacter_of_ne_one
import Theorems.hex_53.hex_32.Thm_GroundTheory_LocalField_artinCharacter_one
import Theorems.hex_3f.hex_52.Thm_GroundTheory_LocalField_differentExponent_tower
import Theorems.hex_cf.hex_63.Thm_GroundTheory_LocalField_lowerIndex_restrictScalars
import Theorems.hex_d1.hex_a9.Thm_GroundTheory_LocalField_ramificationIndex_mul_residueDegree
import Theorems.hex_b3.hex_0e.Thm_GroundTheory_LocalField_residueDegree_tower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.lowerIndex_restrictScalars



set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel Module Representation
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L]
variable (M : IntermediateField K L)
variable [IsGalois K L]
open Classical
namespace GroundTheory.LocalField
theorem _root_.solution (h : L ≃ₐ[M] L) :
    (artinCharacter K L (h.restrictScalars K) : ℂ) =
      residueDegree K M * artinCharacter M L h +
        if h = 1 then (Nat.card (L ≃ₐ[M] L) : ℂ) * (residueDegree K M * differentExponent K M : ℕ)
        else 0 := by
  by_cases h1 : h = 1
  · subst h1
    rw [if_pos rfl, show (1 : L ≃ₐ[M] L).restrictScalars K = 1 from AlgEquiv.ext fun _ ↦ rfl,
      artinCharacter_one, artinCharacter_one, IsGalois.card_aut_eq_finrank,
      ← ramificationIndex_mul_residueDegree M L, residueDegree_tower K M L,
      differentExponent_tower K M L]
    push_cast
    ring
  · have h1' : h.restrictScalars K ≠ 1 := by
      intro h'
      apply h1
      ext x
      exact congrArg (fun σ : L ≃ₐ[K] L ↦ σ x) h'
    rw [if_neg h1, artinCharacter_of_ne_one h1', artinCharacter_of_ne_one h1,
      lowerIndex_restrictScalars, residueDegree_tower K M L]
    push_cast
    ring
end GroundTheory.LocalField
