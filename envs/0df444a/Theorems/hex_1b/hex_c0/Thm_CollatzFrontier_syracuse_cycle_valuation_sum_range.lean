-- Prove2me | Theorems.hex_1b.hex_c0.Thm_CollatzFrontier_syracuse_cycle_valuation_sum_range
-- name    : CollatzFrontier.syracuse_cycle_valuation_sum_range
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T19:35:44.899426+00:00
-- url     : https://prove2.me/theorems/1bc0efd7-7bb4-5534-9ee0-2b0e8a074ca6
-- title:
--   The valuation sum lies between p and 2p
-- statement:
--   In a nontrivial Syracuse cycle of period p, the sum K of v₂(3x+1) satisfies p ≤ K < 2p. The lower bound holds because 3x+1 is even at every odd state; the upper bound follows from the proved unconditional 5K ≤ 8p. Thus the mean valuation is strictly between 1 and 2.
-- source:
--   Combining oddness with the unconditional valuation-sum upper bound.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
open scoped BigOperators
/-- For a nontrivial Syracuse cycle of period p with valuation sum K, `p ≤ K` (every state is odd) and `K < 2p` (from `5K ≤ 8p`). -/
theorem syracuse_cycle_valuation_sum_range (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let K := ∑ i ∈ Finset.range p, f i
    p ≤ K ∧ K < 2 * p := by sorry
end CollatzFrontier
