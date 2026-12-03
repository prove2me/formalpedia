-- Prove2me | Theorems.hex_18.hex_53.Thm_CollatzFrontier_syracuse_cycle_valuation_sum_bound_from_seventy_five
-- name    : CollatzFrontier.syracuse_cycle_valuation_sum_bound_from_seventy_five
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T01:52:03.418777+00:00
-- url     : https://prove2.me/theorems/18535291-26b7-5678-b6bb-338415be18d2
-- title:
--   The valuation sum is bounded by (3 + 1/75)^p
-- statement:
--   Since the minimum of a nontrivial Syracuse cycle is at least 75, every state x satisfies 75(3x+1) ≤ 226x. Multiplying over the period and using the exact product identity gives 2^K·75^p ≤ 226^p, i.e. 2^{K/p} ≤ 3 + 1/75.
-- source:
--   Numeric instance of the sharp minimum-controlled bound with the ≥75 minimum.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
open scoped BigOperators
/-- In a nontrivial Syracuse cycle every state is at least 75, so `75(3x+1) ≤ 226x`; with the product identity this gives `2^K · 75^p ≤ 226^p`, i.e. `2^{K/p} ≤ 3 + 1/75`. -/
theorem syracuse_cycle_valuation_sum_bound_from_seventy_five (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let K := ∑ i ∈ Finset.range p, f i
    2 ^ K * 75 ^ p ≤ 226 ^ p := by sorry
end CollatzFrontier
