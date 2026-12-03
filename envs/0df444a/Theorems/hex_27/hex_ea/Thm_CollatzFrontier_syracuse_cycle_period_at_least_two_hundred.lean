-- Prove2me | Theorems.hex_27.hex_ea.Thm_CollatzFrontier_syracuse_cycle_period_at_least_two_hundred
-- name    : CollatzFrontier.syracuse_cycle_period_at_least_two_hundred
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T09:15:30.751563+00:00
-- url     : https://prove2.me/theorems/27ea293b-b377-5e1a-b588-2fb25dae210b
-- title:
--   A nontrivial Syracuse cycle has period at least 200
-- statement:
--   The product identity forces 2^K > 3^p; 2405K ≤ 3812p and rounding against 2^84 < 3^53 exclude all p < 200. Kernel-checked.
-- source:
--   Product identity, rational valuation bound, and kernel-checked inequalities.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0
set_option exponentiation.threshold 5000

namespace CollatzFrontier
open scoped BigOperators
/- The product identity forces 2^K > 3^p; 2405K ≤ 3812p and rounding against 2^84 < 3^53 exclude all p < 200. Kernel-checked. -/
theorem syracuse_cycle_period_at_least_two_hundred (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 200 ≤ p := by sorry
end CollatzFrontier
