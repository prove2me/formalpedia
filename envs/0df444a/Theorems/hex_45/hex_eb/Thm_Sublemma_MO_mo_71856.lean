-- Prove2me | Theorems.hex_45.hex_eb.Thm_Sublemma_MO_mo_71856
-- name    : Sublemma.MO.mo_71856
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T23:22:51.560551+00:00
-- url     : https://prove2.me/theorems/45eb1e37-4430-5b2d-a6ac-795c1ca8550c
-- title:
--   An Euler product for ζ(3)
-- statement:
--   # An Euler product for ζ(3)
--
--   The question asks whether the identity
--   `ζ(3) = (2 π^4 / 315) * ∏_{n} (1 - 1 / (p_n - p_n^2))`
--   (product over all primes `p_n`) is known. This file formalizes exactly this identity:
--   the infinite product runs over all primes (as an unconditional product over the type
--   of primes, taken in `ℂ`), and `ζ` is the Riemann zeta function of Mathlib.
--
--   Source: https://mathoverflow.net/questions/71856
--   Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-- source:
--   https://mathoverflow.net/questions/71856

import Mathlib

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_71856 : riemannZeta 3 =
    (2 * (Real.pi : ℂ) ^ 4 / 315) *
      ∏' p : Nat.Primes, (1 - 1 / ((p : ℂ) - (p : ℂ) ^ 2)) := by sorry
end Sublemma.MO
