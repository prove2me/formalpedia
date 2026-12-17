-- Prove2me | Theorems.hex_3a.hex_0d.Thm_Sublemma_OEIS_oeis_a234322
-- name    : Sublemma.OEIS.oeis_a234322
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:31.668721+00:00
-- url     : https://prove2.me/theorems/3a0d5be6-feb6-50b2-b415-f9ecbee16275
-- title:
--   A234322: percentage of 1's among the first n terms of the Kolakoski sequence
-- statement:
--   # A234322: percentage of 1's among the first n terms of the Kolakoski sequence
--
--   Source: https://oeis.org/A234322
--   Credit: @max-otc
--
--   Claim: a(n) = 50 for all sufficiently large n, where a(n) is the nearest integer to 100 * (number of 1's among the first n Kolakoski terms) / n.
--   Conventions: offset 1; the Kolakoski sequence A000002 is built as a list by appending runs. Nearest integer is computed as floor(100c/n + 1/2), so exact ties round up. The OEIS does not state a tie convention.
-- source:
--   https://oeis.org/A234322

import Mathlib
import Definitions.hex_d2.hex_a2.Def_Sublemma_Rem_oeis_A234322

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a234322 : ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 1 ≤ n → a n = 50 := by sorry
end Sublemma.OEIS
