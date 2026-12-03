-- Prove2me | Theorems.hex_48.hex_9a.Thm_CollatzFrontier_syracuse_cycle_valuation_sum_bound_from_forty_one
-- name    : CollatzFrontier.syracuse_cycle_valuation_sum_bound_from_forty_one
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T00:57:53.321171+00:00
-- url     : https://prove2.me/theorems/489a5dff-c8a5-58c6-8fc5-f8f3d899f42c
-- title:
--   The valuation sum is bounded by (3 + 1/41)^p
-- statement:
--   Since a nontrivial Syracuse cycle minimum is at least 41, every state x satisfies x ≥ 41 and hence 41(3x+1) ≤ 124x. Multiplying over the period and applying the exact product identity gives 2^K·41^p ≤ 124^p, i.e. the mean valuation satisfies 2^{K/p} ≤ 3 + 1/41.
-- source:
--   Numeric instance of the sharp minimum-controlled valuation bound.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
open scoped BigOperators
/-- In a nontrivial Syracuse cycle, every state is at least 41, so `41(3x+1) ≤ 124x` at every state; with the product identity this yields `2^K · 41^p ≤ 124^p`, i.e. `2^{K/p} ≤ 3 + 1/41`. -/
theorem syracuse_cycle_valuation_sum_bound_from_forty_one (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let K := ∑ i ∈ Finset.range p, f i
    2 ^ K * 41 ^ p ≤ 124 ^ p := by sorry
end CollatzFrontier
