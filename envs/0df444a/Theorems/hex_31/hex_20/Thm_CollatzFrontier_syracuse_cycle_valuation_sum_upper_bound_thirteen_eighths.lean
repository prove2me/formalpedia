-- Prove2me | Theorems.hex_31.hex_20.Thm_CollatzFrontier_syracuse_cycle_valuation_sum_upper_bound_thirteen_eighths
-- name    : CollatzFrontier.syracuse_cycle_valuation_sum_upper_bound_thirteen_eighths
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T19:18:19.919254+00:00
-- url     : https://prove2.me/theorems/3120bc4e-f5c2-43e6-828c-8148eba730a7
-- title:
--   A nontrivial cycle has mean valuation at most 13/8
-- statement:
--   No cycle minimum can be 3, 5, 7, 9, 11 or 13, since the Syracuse trajectory of each of these falls below the minimum; hence every cycle state is at least 15. Then 45(3x+1) ≤ 138x at every state, and the exact product identity gives 45^p·2^K ≤ 138^p. Raising to the eighth power and assuming 8K > 13p forces 137749507200000000^p < 131532383853732096^p, impossible. Therefore K/p ≤ 13/8.
-- source:
--   Sharper pointwise bound from an improved cycle-minimum lower bound.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
open scoped BigOperators
/-- For a nontrivial Syracuse cycle of period p, let K be the sum of `v₂(3x+1)` over its states. Then `8 * K ≤ 13 * p`, improving `3K ≤ 5p`. States 3, 5, 7, 9, 11, 13 all descend below the cycle minimum, so every state is at least 15 and `45(3x+1) ≤ 138x`; combine with the exact product identity. -/
theorem syracuse_cycle_valuation_sum_upper_bound_thirteen_eighths (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let K := ∑ i ∈ Finset.range p, f i
    8 * K ≤ 13 * p := by sorry
end CollatzFrontier
