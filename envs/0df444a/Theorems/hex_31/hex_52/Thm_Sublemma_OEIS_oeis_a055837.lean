-- Prove2me | Theorems.hex_31.hex_52.Thm_Sublemma_OEIS_oeis_a055837
-- name    : Sublemma.OEIS.oeis_a055837
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:15:59.121107+00:00
-- url     : https://prove2.me/theorems/3152926b-dd4c-571f-b92e-f472b9af772a
-- title:
--   A055837: T(2n+3, n), T given by A055830 (Mathar's recurrence)
-- statement:
--   # A055837: T(2n+3, n), T given by A055830 (Mathar's recurrence)
--
--   Source: https://oeis.org/A055837 (triangle: https://oeis.org/A055830)
--   Credit: @SSmurf
--
--   The triangle A055830 (Kimberling; diagonal differences of A037027) is given in its FORMULA section
--   (Philippe Deléham, Nov 05 2006) by
--   `T(n,k) = 0 if k > n or if k < 0, T(0,0) = 1, T(1,1) = 0, T(n,k) = T(n-1,k-1) + T(n-1,k) + T(n-2,k)`.
--   It begins 1; 1, 0; 2, 1, 0; 3, 3, 1, 0; 5, 7, 4, 1, 0; 8, 15, 12, 5, 1, 0.
--
--   A055837 (offset 0) is `a(n) = T(2n+3, n)`: 3, 15, 73, 361, 1806, 9122, 46425, ….
--
--   The conjecture formalized here (R. J. Mathar, Mar 13 2016, FORMULA section of A055837):
--
--     5*n*(n+2)*(11*n-4)*a(n) + (-242*n^3-330*n^2+29*n+42)*a(n-1) - 3*(3*n-1)*(11*n+7)*(3*n-2)*a(n-2) = 0.
--
--   Formalization notes.
--   * `T` is defined by the recursion above with rows 0 and 1 equal to `1` and `1, 0`; terms with a
--     negative column index are omitted, and `T(n,k) = 0` for `k > n` then follows from the recursion.
--   * The recurrence is stated for every `n` for which all three terms are in the sequence, i.e.
--     `n ≥ 2`. Terms and coefficients are in `ℤ`.
--   * With the definition below `a` starts 3, 15, 73, 361, 1806, 9122, 46425, as in the entry, and the
--     recurrence was checked numerically for `2 ≤ n ≤ 59`.
-- source:
--   https://oeis.org/A055837 (triangle: https://oeis.org/A055830)

import Mathlib
import Definitions.hex_6f.hex_8b.Def_Sublemma_Rem_oeis_a055837

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a055837 : ∀ n : ℕ, 2 ≤ n →
    5 * (n : ℤ) * ((n : ℤ) + 2) * (11 * (n : ℤ) - 4) * a n
      + (-242 * (n : ℤ) ^ 3 - 330 * (n : ℤ) ^ 2 + 29 * (n : ℤ) + 42) * a (n - 1)
      - 3 * (3 * (n : ℤ) - 1) * (11 * (n : ℤ) + 7) * (3 * (n : ℤ) - 2) * a (n - 2) = 0 := by sorry
end Sublemma.OEIS
