-- Prove2me | Theorems.hex_09.hex_5f.Thm_CollatzFrontier_syracuse_cycle_valuation_sum_bound_63_100
-- name    : CollatzFrontier.syracuse_cycle_valuation_sum_bound_63_100
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T02:30:18.583229+00:00
-- url     : https://prove2.me/theorems/095f2edd-416e-5c56-8e95-0e06a01a3bc2
-- title:
--   The valuation sum satisfies 63K ≤ 100p
-- statement:
--   Using the improved minimum 219 gives 2^K·219^p ≤ 658^p. The exact integer inequality 2^100·219^63 > 658^63 then yields K/p ≤ 100/63 ≈ 1.58730, improving 62/39 ≈ 1.58974. Kernel-checked, no enumeration of states.
-- source:
--   Generic rational valuation-bound lemma applied to the convergent 100/63.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
open scoped BigOperators
/-- In a nontrivial Syracuse cycle, `63*K ≤ 100*p`, i.e. `K/p ≤ 100/63 ≈ 1.58730`, sharpening `39*K ≤ 62*p`. It follows from `2^K·219^p ≤ 658^p` and `2^100·219^63 > 658^63`. -/
theorem syracuse_cycle_valuation_sum_bound_63_100 (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    63 * (∑ i ∈ Finset.range p, (3 * syracuseStep^[i] m + 1).factorization 2) ≤ 100 * p := by sorry
end CollatzFrontier
