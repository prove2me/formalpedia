-- Prove2me | Theorems.hex_3c.hex_58.Thm_CollatzFrontier_syracuse_cycle_valuation_sum_bound_27_43
-- name    : CollatzFrontier.syracuse_cycle_valuation_sum_bound_27_43
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T02:02:41.50371+00:00
-- url     : https://prove2.me/theorems/3c585584-46cb-5c74-b421-1cc27b0731fe
-- title:
--   The valuation sum satisfies 27K ≤ 43p
-- statement:
--   From 2^K·123^p ≤ 370^p and the exact integer inequality 2^43·123^27 > 370^27, if 27K > 43p then raising the bounds to the 27th power yields a contradiction. Hence K/p ≤ 43/27 ≈ 1.5926, improving the earlier bound K/p ≤ 8/5 = 1.6. Kernel-checked, no enumeration.
-- source:
--   Rational valuation bound derived from the sharp minimum-controlled product bound.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
open scoped BigOperators
/-- In a nontrivial Syracuse cycle, the sum K of the 2-adic valuations over one period satisfies `27*K ≤ 43*p`. This sharpens the earlier `5*K ≤ 8*p` using the ≥123 minimum and the exact inequality `2^43 · 123^27 > 370^27`. -/
theorem syracuse_cycle_valuation_sum_bound_27_43 (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    27 * (∑ i ∈ Finset.range p, (3 * syracuseStep^[i] m + 1).factorization 2) ≤ 43 * p := by sorry
end CollatzFrontier
