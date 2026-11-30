-- Prove2me | Theorems.hex_1d.hex_5f.Thm_GlobalTheory_exists_unit_dirichletCharacter_ne_one_ne_one
-- name    : GlobalTheory.exists_unit_dirichletCharacter_ne_one_ne_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:26:31.684835+00:00
-- url     : https://prove2.me/theorems/1d5f94f3-8a78-41f9-8a66-ad00251d01f1
-- title:
--   Global Theory: exists unit dirichlet Character ne one ne one
-- statement:
--   The Global Theory construction uses the exists unit dirichlet Character ne one ne one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SmoothingIntegersTwoCharacters.lean#L5-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SmoothingIntegersTwoCharacters.lean#L5-L16

import Mathlib
import Definitions.hex_c1.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothingIntegersTwoCharacters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.exists_unit_dirichletCharacter_ne_one_ne_one {N : ℕ} (θ₁ θ₂ : DirichletCharacter ℂ N)
    (h₁ : θ₁ ≠ 1) (h₂ : θ₂ ≠ 1) :
    ∃ u : (ZMod N)ˣ, θ₁ (u : ZMod N) ≠ 1 ∧ θ₂ (u : ZMod N) ≠ 1 := by sorry
