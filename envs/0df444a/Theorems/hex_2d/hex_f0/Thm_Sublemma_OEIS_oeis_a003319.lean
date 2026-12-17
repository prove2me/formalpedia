-- Prove2me | Theorems.hex_2d.hex_f0.Thm_Sublemma_OEIS_oeis_a003319
-- name    : Sublemma.OEIS.oeis_a003319
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-17T03:01:44.191744+00:00
-- url     : https://prove2.me/theorems/2df05838-3879-5a8a-89c7-d0dae6cd22d6
-- title:
--   A003319: connected permutations and the array A370380
-- statement:
--   # A003319: connected permutations and the array A370380
--
--   Source: https://oeis.org/A003319
--   -- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
--
--   Conjecture (listed in A003319): `a(n) = A370380(n-2, 0)` for `n > 1`, where `a(n)` is the number
--   of connected (indecomposable) permutations of `[1..n]`: those not fixing `[1..j]` setwise for
--   any `0 < j < n`.
--
--   Conventions:
--   * `A370380` is the array `A(n, k) = (k+2) A(n-1, k+1) + ∑_{j=0}^{k} A(n-1, j)` with
--     `A(0, k) = 1` (from its OEIS entry).
--   * The entry also states `a(n) = A370381(n-2, 0)`; this file states the `A370380` form.
--   * Permutations of `Fin n`; "fixing `[1..j]`" means mapping `{0, …, j-1}` onto itself.
-- source:
--   https://oeis.org/A003319

import Mathlib
import Definitions.hex_d4.hex_91.Def_Sublemma_Rem_oeis_a003319

set_option autoImplicit false

open Problem

namespace Sublemma.OEIS
theorem oeis_a003319 : ∀ n : ℕ, 1 < n → a n = A (n - 2) 0 := by sorry
end Sublemma.OEIS
