-- Prove2me | Theorems.hex_02.hex_46.Thm_GlobalTheory_T_intertwiner_zero_of_quadratic_twists
-- name    : GlobalTheory.T.intertwiner_zero_of_quadratic_twists
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T00:31:02.616693+00:00
-- url     : https://prove2.me/theorems/02465ba5-6009-5877-9e0f-37c40199e62b
-- title:
--   T: intertwiner zero of quadratic twists
-- statement:
--   The T construction uses the intertwiner zero of quadratic twists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/RealGaloisRepresentations/IwahoriSphericalTransfer/IntertwinerZeroOfQuadraticTwists.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/RealGaloisRepresentations/IwahoriSphericalTransfer/IntertwinerZeroOfQuadraticTwists.lean#L5-L6

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_10.hex_39.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IntertwinerZeroOfQuadraticTwists
import Definitions.hex_3e.hex_6a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_RealGaloisRepresentations_IwahoriSphericalTransfer_IntertwinerZeroOfQuadraticTwists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.N

theorem GlobalTheory.T.intertwiner_zero_of_quadratic_twists : ∀ (Γ k : Type) [Group Γ] [Field k] [CharZero k] (n : ℕ) (ρ₀ ρ ρ' : Γ →* GL (Fin n) k) (η₀ χ₁ χ₂ : Γ →* ℤˣ), (∀ g, η₀ g = 1 → ρ g = ρ₀ g) → (∀ g, η₀ g = 1 → ρ' g = ρ₀ g) → IsSSRep ρ → IsSSRep ρ' → (∀ c : Γ →* ℤˣ, (c = χ₁ ∨ c = χ₂ ∨ c = χ₁ * χ₂ ∨ c = χ₁ * η₀ ∨ c = χ₂ * η₀ ∨ c = χ₁ * χ₂ * η₀) → ∀ X : Matrix (Fin n) (Fin n) k, (∀ g, ((ρ₀ g : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) * X = ((c g : ℤ) : k) • (X * ((ρ₀ g : GL (Fin n) k) : Matrix (Fin n) (Fin n) k))) → X = 0) → (∀ g, χ₁ g = 1 → χ₂ g = 1 → ((ρ g : GL (Fin n) k) : Matrix (Fin n) (Fin n) k).trace = ((ρ' g : GL (Fin n) k) : Matrix (Fin n) (Fin n) k).trace) → ∀ g, ((ρ g : GL (Fin n) k) : Matrix (Fin n) (Fin n) k).trace = ((ρ' g : GL (Fin n) k) : Matrix (Fin n) (Fin n) k).trace := by sorry
