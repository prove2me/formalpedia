-- Prove2me | Theorems.hex_2c.hex_a1.Thm_PvsNP_output_only_mismatch_forces_fine_slice
-- name    : PvsNP.output_only_mismatch_forces_fine_slice
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T19:18:44.518731+00:00
-- url     : https://prove2.me/theorems/2ca17635-af2a-5530-a060-f908fb13e92f
-- title:
--   A single certified zero of a mismatch sweep forces the fine slice
-- statement:
--   A partial Boolean tableau marks each value as unknown or as a known bit. Each known disjunction of neighboring cells must be valid under every independent choice of parent bits allowed by their two claims. The base row checks parity disagreements between two source tracks, shifted by one site, using the same independent-completion rule. A single known zero forces the exact payload values of both source tracks throughout its whole base interval.
-- source:
--   The elementary backward causal cone of a nearest-neighbor Boolean sweep, used to study partial P vs NP computation certificates.

import Mathlib

set_option autoImplicit false

theorem PvsNP.output_only_mismatch_forces_fine_slice (claim : ℕ → ℕ → Option Bool)
    (left right : ℕ → Option Bool) (payload : ℕ → Bool)
    (valid : ∀ t a b, claim (t + 1) a = some b →
      ∀ x y, (claim t a = none ∨ claim t a = some x) →
        (claim t (a + 1) = none ∨ claim t (a + 1) = some y) → (x || y) = b)
    (comparison : ∀ a, claim 0 a = some false →
      ∀ x y, (left a = none ∨ left a = some x) →
        (right (a + 1) = none ∨ right (a + 1) = some y) → xor x y = false)
    (truthful : ∀ a b, left a = some b → b = payload a)
    (t address : ℕ) (target : claim t address = some false) :
    ∀ offset ≤ t, left (address + offset) = some (payload (address + offset)) ∧
      right (address + offset + 1) = some (payload (address + offset)) := by
  sorry
