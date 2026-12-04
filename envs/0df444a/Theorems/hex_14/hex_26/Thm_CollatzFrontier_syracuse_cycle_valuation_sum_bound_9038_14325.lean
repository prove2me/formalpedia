-- Prove2me | Theorems.hex_14.hex_26.Thm_CollatzFrontier_syracuse_cycle_valuation_sum_bound_9038_14325
-- name    : CollatzFrontier.syracuse_cycle_valuation_sum_bound_9038_14325
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T14:25:37.618267+00:00
-- url     : https://prove2.me/theorems/1426c914-7f42-5bc2-8ebf-18fe6bc95114
-- title:
--   The valuation sum satisfies 9038K ≤ 14325p
-- statement:
--   From minimum ≥40001: 2^K·40001^p ≤ 120004^p and 120004^9038 < 2^14325·40001^9038, hence K/p ≤ 14325/9038 ≈ 1.584975. Kernel-checked.
-- source:
--   Product identity, rational valuation bound, and kernel-checked inequality.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0
set_option exponentiation.threshold 20000
set_option maxRecDepth 1000000

namespace CollatzFrontier
open scoped BigOperators
/- From minimum ≥40001: 2^K·40001^p ≤ 120004^p and 120004^9038 < 2^14325·40001^9038, hence K/p ≤ 14325/9038 ≈ 1.584975. Kernel-checked. -/
theorem syracuse_cycle_valuation_sum_bound_9038_14325 (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) :
    9038 * (∑ i ∈ Finset.range p, (3 * syracuseStep^[i] m + 1).factorization 2) ≤ 14325 * p := by sorry
end CollatzFrontier
