-- Prove2me | Theorems.hex_28.hex_5b.Thm_Sublemma_OEIS_oeis_a363410
-- name    : Sublemma.OEIS.oeis_a363410
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T12:34:41.801258+00:00
-- url     : https://prove2.me/theorems/285b20bf-91e2-50ec-be36-fb2fd790e2ab
-- title:
--   A363410: a(n) = 1/sqrt(2) * the imaginary part of Product_{k = 1..n} (1 + k*sqrt(-2)).
-- statement:
--   # A363410: a(n) = 1/sqrt(2) * the imaginary part of Product_{k = 1..n} (1 + k*sqrt(-2)).
--
--   Source: https://oeis.org/A363410 (Peter Bala)
--   Credit: @Squee451
--
--   Data (offset 0): 0, 1, 3, -6, -90, 45, 5607, 8316, -616572, -2517075, 106354215, 779869134, ...
--
--   The entry's comments divide the primes into three types, following Moll's study of A105750;
--   "Type 1: primes p that do not divide any element of the sequence {a(n)}", and then:
--   "We conjecture that in this case, unlike in A105750, the set of type 1 primes is empty; that is,
--   every prime p divides some term of this sequence."
--
--   Conventions.
--   * `sqrt(-2)` is `i * sqrt 2`, so `a n` is the imaginary part of the complex product divided by the
--     real number `sqrt 2`. The terms are integers; `a n` is defined here as a real number, exactly as in
--     the title, and "p divides a(n)" is written `a n = p * q` for an integer `q`.
--   * a(0) = 0 (empty product), which every prime divides trivially; the entry's valuation tables run
--     over n >= 1. The statement therefore asks for an index `n ≥ 1`.
--   * The entry's other conjectures (the description of the type 2 and type 3 primes and the asymptotic
--     valuation) are not part of this statement.
-- source:
--   https://oeis.org/A363410 (Peter Bala)

import Mathlib
import Definitions.hex_9a.hex_d2.Def_Sublemma_Rem_oeis_a363410

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a363410 : ∀ p : ℕ, p.Prime → ∃ n : ℕ, 1 ≤ n ∧ ∃ q : ℤ, a n = (p : ℝ) * (q : ℝ) := by sorry
end Sublemma.OEIS
