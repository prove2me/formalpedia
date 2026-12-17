-- Prove2me | Theorems.hex_11.hex_55.Thm_Sublemma_OEIS_oeis_a296141
-- name    : Sublemma.OEIS.oeis_a296141
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T12:34:24.176476+00:00
-- url     : https://prove2.me/theorems/1155d18e-062a-56cd-bdb1-a178e298195f
-- title:
--   A296141: Barker's recurrence
-- statement:
--   # A296141: Barker's recurrence
--
--   Source: https://oeis.org/A296141
--   Credit: @ivillar
--
--   Wesley Ivan Hurt's sequence: the sum of the smaller parts of the partitions of n into two distinct parts with the larger part even,
--   a(n) = Sum_{i=1..floor((n-1)/2)} i * ((n-i+1) mod 2) (offset 1; data 0, 0, 1, 0, 1, 2, 4, 2, 4, 6, ...).
--   Colin Barker conjectured (Dec 06 2017) a(n) = a(n-1) + 2*a(n-4) - 2*a(n-5) - a(n-8) + a(n-9)
--   for n > 9.
--
--   Formalization notes:
--   * The recurrence is stated over ℤ.
--   * Barker's generating function x^3*(1 - x + x^2 + x^3) / ((1 - x)^3*(1 + x)^2*(1 + x^2)^2) is the rational function determined by this
--     recurrence and the initial terms; it is not restated.
-- source:
--   https://oeis.org/A296141

import Mathlib
import Definitions.hex_63.hex_b4.Def_Sublemma_Rem_oeis_a296141

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a296141 : ∀ n : ℕ, 9 < n →
    (a n : ℤ) = a (n - 1) + 2 * a (n - 4) - 2 * a (n - 5) - a (n - 8) + a (n - 9) := by sorry
end Sublemma.OEIS
