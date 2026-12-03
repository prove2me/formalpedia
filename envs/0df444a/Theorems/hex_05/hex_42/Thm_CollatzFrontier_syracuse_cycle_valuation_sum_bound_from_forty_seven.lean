-- Prove2me | Theorems.hex_05.hex_42.Thm_CollatzFrontier_syracuse_cycle_valuation_sum_bound_from_forty_seven
-- name    : CollatzFrontier.syracuse_cycle_valuation_sum_bound_from_forty_seven
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T01:15:18.801959+00:00
-- url     : https://prove2.me/theorems/05424023-f927-52fc-92f3-287a99fb4c41
-- title:
--   The valuation sum is bounded by (3 + 1/47)^p
-- statement:
--   Since the minimum of a nontrivial Syracuse cycle is at least 47, every state x satisfies 47(3x+1) ≤ 142x. Multiplying over the period and using the exact product identity gives 2^K·47^p ≤ 142^p, i.e. 2^{K/p} ≤ 3 + 1/47.
-- source:
--   Numeric instance of the sharp minimum-controlled bound with the ≥47 minimum.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
open scoped BigOperators
/-- In a nontrivial Syracuse cycle every state is at least 47, so `47(3x+1) ≤ 142x`; with the product identity this gives `2^K · 47^p ≤ 142^p`, i.e. `2^{K/p} ≤ 3 + 1/47`. -/
theorem syracuse_cycle_valuation_sum_bound_from_forty_seven (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let K := ∑ i ∈ Finset.range p, f i
    2 ^ K * 47 ^ p ≤ 142 ^ p := by sorry
end CollatzFrontier
