-- Prove2me | Theorems.hex_1f.hex_56.Thm_GlobalTheory_T_stable_submodule_meets_character_type_vectors
-- name    : GlobalTheory.T.stable_submodule_meets_character_type_vectors
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:37:35.854589+00:00
-- url     : https://prove2.me/theorems/1f56594f-bceb-4868-9e16-4349dd8a962c
-- title:
--   T: stable submodule meets character type vectors
-- statement:
--   The T construction uses the stable submodule meets character type vectors property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/StableSubmoduleMeetsCharacterTypeVectorsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/StableSubmoduleMeetsCharacterTypeVectorsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_25.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StableSubmoduleMeetsCharacterTypeVectors
import Mathlib
import Definitions.hex_78.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UupEqOneOfLeOne
import Definitions.hex_cd.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StableSubmoduleMeetsCharacterTypeVectorsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MeetsGen
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.stable_submodule_meets_character_type_vectors : ∀ {K G V : Type} [Field K] [Group G] [Fintype G] [AddCommGroup V] [Module K V] (ρ : G →* (V ≃ₗ[K] V)) (U : Subgroup G) [Fintype U] (ψ : U →* Kˣ) (e : MonoidAlgebra K G) (b : G → MonoidAlgebra K G), e = ∑ g : G, MonoidAlgebra.single g (1 : K) * pU U (fun u => (((ψ u)⁻¹ : Kˣ) : K)) * b g → ∀ (W : Submodule K V), W ≠ ⊥ → (∀ g x, x ∈ W → ρ g x ∈ W) → (∀ x ∈ W, MonoidAlgebra.lift K (Module.End K V) G (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp ρ) e x = x) → W ⊓ (⨅ u : U, LinearMap.ker ((ρ u).toLinearMap - (((ψ u : Kˣ) : K)) • LinearMap.id)) ≠ ⊥ := by sorry
