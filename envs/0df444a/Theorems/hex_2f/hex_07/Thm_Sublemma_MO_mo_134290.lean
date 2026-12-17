-- Prove2me | Theorems.hex_2f.hex_07.Thm_Sublemma_MO_mo_134290
-- name    : Sublemma.MO.mo_134290
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T23:22:08.899872+00:00
-- url     : https://prove2.me/theorems/2f07f358-bd1c-5e6b-8aba-ee856e2d4e06
-- title:
--   Gluing of the cubic piece of the continuous extension of Hofstadter's Q sequence
-- statement:
--   # Gluing of the cubic piece of the continuous extension of Hofstadter's Q sequence
--
--   Question (on the functional equation of Hofstadter's Q sequence, `Q 1 = Q 2 = 1`,
--   `Q n = Q (n - Q (n-1)) + Q (n - Q (n-2))`): with `a = (9 - sqrt 89)/4` let
--   `f x = a x^3 + (1/2 - 6a) x^2 + (11a - 3/2) x + 2 - 6a` for `x <= 3` and
--   `f x = f (x - f (x-1)) + f (x - f (x-2))` for `x > 3`. The question asserts that, by the choice
--   of the cubic, `f` is well defined, positive, continuous and differentiable, and `f n = Q n`.
--
--   Formalized here: the facts about the cubic piece `p` (the formula for `x <= 3`) that make the gluing
--   at `x = 3` work, namely `p 1 = p 2 = 1` (the values `Q 1`, `Q 2`), the functional equation at
--   `x = 3` (`p 3 = p (3 - p 2) + p (3 - p 1)`, i.e. `Q 3 = 2`), equality of the derivative of the cubic at
--   `3` with the derivative at `3` of the right-hand side of the functional equation (chain rule, all
--   arguments lying in the region `x <= 3` where `f = p`), and positivity of `p` on `x <= 3`.
--   The statements about the full recursively defined function `f` on `x > 3` and the open questions
--   are NOT formalized.
--
--   Source: https://mathoverflow.net/questions/134290
--   Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-- source:
--   https://mathoverflow.net/questions/134290

import Mathlib

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_134290 : ∀ a : ℝ, a = (9 - Real.sqrt 89) / 4 → ∀ p : ℝ → ℝ,
    (∀ x, p x = a * x ^ 3 + (1 / 2 - 6 * a) * x ^ 2 + (11 * a - 3 / 2) * x + 2 - 6 * a) →
    p 1 = 1 ∧ p 2 = 1 ∧ p 3 = p (3 - p 2) + p (3 - p 1) ∧
    deriv p 3 = deriv p (3 - p 2) * (1 - deriv p 2) + deriv p (3 - p 1) * (1 - deriv p 1) ∧
    ∀ x : ℝ, x ≤ 3 → 0 < p x := by sorry
end Sublemma.MO
