-- Prove2me | Theorems.hex_01.hex_ec.Thm_Sublemma_OEIS_oeis_a391959
-- name    : Sublemma.OEIS.oeis_a391959
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T13:06:25.259822+00:00
-- url     : https://prove2.me/theorems/01ec48b2-f23a-51fb-88c3-5aed5f22efe1
-- title:
--   A391959: Second column of A391957 (exponent of 3 in A391956)
-- statement:
--   # A391959: Second column of A391957 (exponent of 3 in A391956)
--
--   Source: https://oeis.org/A391959
--
--   The entry: A391959 is the second column of the triangle A391957, whose row `n` lists the
--   exponents of the primes `2, 3, 5, ...` in the prime factorization of A391956(n); so `a(n)` is
--   the exponent of the prime `3` in A391956(n) (offset 0, data 0, 0, 0, 5, 3, 1, 10, 6, 2, 32,
--   24, 16, 31, 21, 11, 30, ...). A391956(n) is `1 / (w_1 w_2 ... w_n)`, where `w_i` are the
--   weights of the `n`-point Laguerre-Gauss quadrature.
--
--   Conjecture (from the formula section of the entry, A.H.M. Smeets, Jan 2026):
--   Conjectured: this sequence can be obtained by the following two rules:
--   (Eq.1) a(3^n) = 3*a(3^(n-1)) + 2*3^n - 1, a(1) = 0 (see also A392083) and
--   (Eq.2) a(n*3^m + 3^(m-1)*k) = a(n*3^m) + a(3^(m-1)) - 2*k*3^(m-1)*Sum_{i = 1..n} A051064(i),
--   0 < k < 3.
--
--   Formalization notes.
--   * A391956(n) is defined by the product formula recorded in A391956 (Vaclav Kotesovec,
--     Jan 16 2026): `a(n) = Product_{k=1..n} k^(4*k - 2*n - 1)`, computed in `ℚ` with integer
--     exponents (some exponents are negative; the product is the positive integer of the entry,
--     e.g. 1, 1, 8, 486, 221184, ...). The exponent of 3 is `padicValRat 3` of this number, which
--     reproduces the data of A391959 with offset 0.
--   * A051064(i) is the 3-adic valuation of `3 i`.
--   * Eq.1 is stated for all `n ≥ 1` together with `a(1) = 0`.
--   * Eq.2 read literally (with the term `a(3^(m-1))` not multiplied by `k`) contradicts the data
--     of the entry already at `n = 1`, `m = 2`, `k = 2`: `a(15) = 30`, while the literal right side
--     is `a(9) + a(3) - 12 = 32 + 5 - 12 = 25`. The intended rule, consistent with all the data
--     and with the analogous rule `... + k*(a(5^(m-1)) - 2*5^(m-1)*Sum ...)` of the sibling column
--     A392135, has `k*a(3^(m-1))`; that is how Eq.2 is stated here (for all `m ≥ 1`, all
--     `n ≥ 0` and `0 < k < 3`). For `k = 1`, and whenever `m = 1`, the two readings agree.
-- source:
--   https://oeis.org/A391959

import Mathlib
import Definitions.hex_97.hex_e2.Def_Sublemma_Rem_oeis_a391959

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a391959 :
    a 1 = 0 ∧
    (∀ n : ℕ, 1 ≤ n → a (3 ^ n) = 3 * a (3 ^ (n - 1)) + 2 * 3 ^ n - 1) ∧
    (∀ n m k : ℕ, 1 ≤ m → 0 < k → k < 3 →
      a (n * 3 ^ m + 3 ^ (m - 1) * k) =
        a (n * 3 ^ m) + k * a (3 ^ (m - 1)) -
          2 * k * 3 ^ (m - 1) * ∑ i ∈ Finset.Icc 1 n, (A051064 i : ℤ)) := by sorry
end Sublemma.OEIS
