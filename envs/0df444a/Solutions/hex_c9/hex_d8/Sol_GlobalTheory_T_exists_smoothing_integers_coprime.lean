-- Prove2me | solution 1 for GlobalTheory.T.exists_smoothing_integers_coprime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:35:41.916295+00:00
-- url     : https://prove2.me/submissions/08b3a2b7-fbd0-4900-b519-ef1ed905da79

import Mathlib
import Definitions.hex_c1.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothingIntegersTwoCharacters
import Mathlib
import Definitions.hex_9f.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothingIntegersTwoCharactersStatement
import Theorems.hex_aa.hex_e7.Thm_GlobalTheory_smoothing_integers_two_characters


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (N l e : ℕ) (θ₁ θ₂ : DirichletCharacter ℂ N) (ψ : DirichletCharacter ℂ l), 0 < N → l.Prime → ¬ l ∣ N → 1 ≤ e → θ₁ ≠ 1 → θ₂ ≠ 1 → ∃ c d : ℕ, 1 < c ∧ 1 < d ∧ c.Coprime (6 * N * l) ∧ d.Coprime (6 * N * l) ∧ (∀ z : ℂ, ‖z‖ = 1 → (c : ℂ) ^ e ≠ z) ∧ ∀ n₁ n₂ : ℤ, (n₁ = 1 ∨ n₁ = -1) → (d : ℂ) ^ 2 ≠ (d : ℂ) ^ (e + 1) * (θ₁ d ^ n₁ * ψ d ^ n₂) ∧ (d : ℂ) ^ 2 ≠ (d : ℂ) ^ (e + 1) * (θ₂ d ^ n₁ * ψ d ^ n₂) := by
  first | exact @GlobalTheory.smoothing_integers_two_characters | exact GlobalTheory.smoothing_integers_two_characters | (intros; apply GlobalTheory.smoothing_integers_two_characters <;> assumption)
end _root_.GlobalTheory.T
