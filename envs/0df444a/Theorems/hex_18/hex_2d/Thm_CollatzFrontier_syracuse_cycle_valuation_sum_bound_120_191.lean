-- Prove2me | Theorems.hex_18.hex_2d.Thm_CollatzFrontier_syracuse_cycle_valuation_sum_bound_120_191
-- name    : CollatzFrontier.syracuse_cycle_valuation_sum_bound_120_191
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T02:05:08.452516+00:00
-- url     : https://prove2.me/theorems/182d83f2-9e94-5d9b-8f0f-d3bd2f5e6e73
-- title:
--   The valuation sum satisfies 120K ≤ 191p
-- statement:
--   A general lemma turns any exact inequality 370^a < 2^b·123^a and 2^K·123^p ≤ 370^p into a·K ≤ b·p. With a=120, b=191 this gives K/p ≤ 191/120 ≈ 1.59167, a small improvement on the earlier 43/27 ≈ 1.59259. Kernel-checked, no enumeration of states.
-- source:
--   Generic rational valuation-bound lemma applied to the convergent 191/120.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
open scoped BigOperators
/-- In a nontrivial Syracuse cycle the valuation sum satisfies `120*K ≤ 191*p`, i.e. `K/p ≤ 191/120 ≈ 1.59167`, sharpening `27*K ≤ 43*p`. It follows from `2^K·123^p ≤ 370^p` and the exact integer inequality `2^191·123^120 > 370^120`. -/
theorem syracuse_cycle_valuation_sum_bound_120_191 (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    120 * (∑ i ∈ Finset.range p, (3 * syracuseStep^[i] m + 1).factorization 2) ≤ 191 * p := by sorry
end CollatzFrontier
