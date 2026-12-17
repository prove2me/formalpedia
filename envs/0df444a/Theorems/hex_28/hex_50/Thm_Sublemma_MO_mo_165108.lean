-- Prove2me | Theorems.hex_28.hex_50.Thm_Sublemma_MO_mo_165108
-- name    : Sublemma.MO.mo_165108
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T01:35:41.832082+00:00
-- url     : https://prove2.me/theorems/285031c1-fdff-5e61-b906-49c83ea72e5a
-- title:
--   The curve (x+y+z)^3 = 27 x y z
-- statement:
--   # The curve (x+y+z)^3 = 27 x y z
--
--   The question observes that `F(x,y,z) = (x+y+z)^3 - 27 x y z` has the remarkable property
--   `F(x^3, y^3, z^3) = prod_{alpha^3 = beta^3 = 1} (x + alpha y + beta z)`.
--
--   This file formalizes exactly this identity over the complex numbers. With
--   `ω = exp(2 π i / 3)` the three cube roots of unity are `ω^0, ω^1, ω^2`, so the right-hand
--   side is the product over `i, j ∈ {0,1,2}` of `x + ω^i y + ω^j z` (nine factors), and the
--   left-hand side is `F` evaluated at `(x^3, y^3, z^3)`.
--
--   Source: https://mathoverflow.net/questions/165108
--   Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-- source:
--   https://mathoverflow.net/questions/165108

import Mathlib
import Definitions.hex_17.hex_1b.Def_Sublemma_Rem_mo_165108

set_option autoImplicit false

open Problem

namespace Sublemma.MO
theorem mo_165108 : ∀ x y z : ℂ,
    F (x ^ 3) (y ^ 3) (z ^ 3) =
      ∏ i : Fin 3, ∏ j : Fin 3,
        (x + Complex.exp (2 * Real.pi * Complex.I / 3) ^ (i : ℕ) * y +
          Complex.exp (2 * Real.pi * Complex.I / 3) ^ (j : ℕ) * z) := by sorry
end Sublemma.MO
