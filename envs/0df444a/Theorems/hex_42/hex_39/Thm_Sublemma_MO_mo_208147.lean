-- Prove2me | Theorems.hex_42.hex_39.Thm_Sublemma_MO_mo_208147
-- name    : Sublemma.MO.mo_208147
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T23:22:22.955797+00:00
-- url     : https://prove2.me/theorems/42391c1c-429a-5390-add8-0806896f4ca1
-- title:
--   Solvability of one linear Diophantine equation in two unknowns
-- statement:
--   # Solvability of one linear Diophantine equation in two unknowns
--
--   For the one-equation, two-unknown case of the underdetermined integer system
--   in the question, ax + by = n is solvable exactly when gcd(a,b) divides n.
--   The theorem allows arbitrary integer coefficients and nonnegative integer n.
--
--   Source: https://mathoverflow.net/questions/208147
--   Formalization: AI-generated with Codex, submitted by @Genbox.
-- source:
--   https://mathoverflow.net/questions/208147

import Mathlib

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_208147 : ∀ a b : ℤ, ∀ n : ℕ,
    (∃ x y : ℤ, a * x + b * y = n) ↔ a.gcd b ∣ n := by sorry
end Sublemma.MO
