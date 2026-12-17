-- Prove2me | Theorems.hex_00.hex_1c.Thm_Sublemma_OEIS_oeis_a079243
-- name    : Sublemma.OEIS.oeis_a079243
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:16:22.721171+00:00
-- url     : https://prove2.me/theorems/001c660f-92fd-5a04-9144-0106ed14ac3e
-- title:
--   OEIS A079243
-- statement:
--   # OEIS A079243
--
--   Source: https://oeis.org/A079243
--   Credit: @saques
--
--   A079243: number of isomorphism classes of associative non-commutative non-anti-associative
--   anti-commutative closed binary operations on a set of order `n`.
--
--   Conjecture (Andrew Howroyd, Jan 26 2022): `a(n) = A000005(n)` for `n > 1`, that is, `a(n)` is the
--   number of positive divisors of `n`.
--
--   ## Formalization notes
--
--   * The four properties follow the definitions of the source cited by the OEIS entry
--     (C. van den Bosch, Closed binary operations on small sets):
--     associative: `(x*y)*z = x*(y*z)` for all `x, y, z`;
--     anti-associative: `(x*y)*z ≠ x*(y*z)` for all `x, y, z`;
--     commutative: `x*y = y*x` for all `x ≠ y`;
--     anti-commutative: `x*y ≠ y*x` for all `x ≠ y`.
--     The sequence counts operations that are associative, not commutative, not anti-associative
--     and anti-commutative.
--   * A set of order `n` is `Fin n`; a closed binary operation is a function
--     `Fin n → Fin n → Fin n`.
--   * Two operations `*` and `∘` are isomorphic if some bijection `σ` of `Fin n` satisfies
--     `σ (a * b) = σ a ∘ σ b` for all `a, b`. The number of isomorphism classes is the cardinality of
--     the quotient of the set of admissible operations by this relation (an equivalence relation).
--   * `A000005(n)` is `(Nat.divisors n).card`.
--   * Brute force over all operations gives `a(2) = 2`, `a(3) = 2`, matching the OEIS data.
-- source:
--   https://oeis.org/A079243

import Mathlib
import Definitions.hex_8c.hex_67.Def_Sublemma_Rem_oeis_a079243

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a079243 : ∀ n : ℕ, 1 < n → a n = (Nat.divisors n).card := by sorry
end Sublemma.OEIS
