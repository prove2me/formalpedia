-- Prove2me | Theorems.hex_35.hex_bd.Thm_CollatzFrontier_syracuse_cycle_valuation_sum_upper_bound_five_thirds
-- name    : CollatzFrontier.syracuse_cycle_valuation_sum_upper_bound_five_thirds
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T19:10:42.844283+00:00
-- url     : https://prove2.me/theorems/35bd6900-7591-55f5-86cd-494d9fe3dc9d
-- title:
--   A nontrivial cycle has mean valuation at most 5/3
-- statement:
--   In a nontrivial Syracuse cycle no state can be 3 or 5, since T(5)=1 and T²(3)=1 would fall below the cycle minimum; hence every state is at least 7 and 21(3x+1) ≤ 66x. Multiplying with the exact product identity gives 21^p·2^K ≤ 66^p. Cubing and assuming 3K > 5p forces 296352^p = (21³·2⁵)^p < 66^{3p} = 287496^p, impossible. Therefore the mean valuation is ≤ 5/3.
-- source:
--   Sharpened pointwise bound from the cycle minimum plus exact product identity.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
open scoped BigOperators
/-- For a nontrivial Syracuse cycle of period p, let K be the sum of `v₂(3x+1)` over its states. Then `3 * K ≤ 5 * p`, improving the `4K ≤ 7p` bound. Every state is at least 7 (3 and 5 would descend below the minimum), so `21(3x+1) ≤ 66x`; combine with the exact product identity and compare `296352^p` with `287496^p`. -/
theorem syracuse_cycle_valuation_sum_upper_bound_five_thirds (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    let f := fun i => (3 * syracuseStep^[i] m + 1).factorization 2
    let K := ∑ i ∈ Finset.range p, f i
    3 * K ≤ 5 * p := by sorry
end CollatzFrontier
