-- Prove2me | Theorems.hex_40.hex_94.Thm_GlobalTheory_exists_linear_sub_pi_mul_form_of_addMonoidHom
-- name    : GlobalTheory.exists_linear_sub_pi_mul_form_of_addMonoidHom
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:47:42.58805+00:00
-- url     : https://prove2.me/theorems/4094874a-9ff1-5cb7-a0ae-c1cb6d6b73f9
-- title:
--   Global Theory: exists linear sub pi mul form of add Monoid Hom
-- statement:
--   The Global Theory construction uses the exists linear sub pi mul form of add Monoid Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLinearSubPiHermitianOfLatticeAddHom.lean#L8-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLinearSubPiHermitianOfLatticeAddHom.lean#L8-L44

import Mathlib
import Definitions.hex_08.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_AppellHumbertNormalFormOfLinearExponent
import Definitions.hex_19.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearSubPiHermitianOfLatticeAddHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex Matrix
open GlobalTheory

theorem GlobalTheory.exists_linear_sub_pi_mul_form_of_addMonoidHom :
    ∀ (g : ℕ) (Λ : Submodule ℤ (Fin g → ℂ)) (H : Matrix (Fin g) (Fin g) ℂ), DiscreteTopology Λ → Submodule.span ℝ (Λ : Set (Fin g → ℂ)) = ⊤ → (∀ z : Fin g → ℂ, z ≠ 0 → 0 < (z ⬝ᵥ H.mulVec (star z)).re) → ∀ p : Λ →+ ℂ, ∃ (f : (Fin g → ℂ) →L[ℂ] ℂ) (v : Fin g → ℂ), ∀ l : Λ, p l = f l - Real.pi * (v ⬝ᵥ H.mulVec (star (l : Fin g → ℂ))) := by sorry
