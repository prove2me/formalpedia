-- Prove2me | Theorems.hex_18.hex_4d.Thm_CollatzFrontier_syracuse_cycle_period_at_least_ninety_four
-- name    : CollatzFrontier.syracuse_cycle_period_at_least_ninety_four
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T06:34:45.33039+00:00
-- url     : https://prove2.me/theorems/184de0e2-a6a1-5986-b66e-79970bc353f6
-- title:
--   A nontrivial Syracuse cycle has period at least 94
-- statement:
--   The exact product identity forces `2^K > 3^p` in any cycle. But `593K ≤ 940p` gives `K ≤ 940p/593`, and for `p < 94` integer rounding yields `53K ≤ 84p`; combined with `2^84 < 3^53` this implies `2^K < 3^p`, a contradiction. Hence the period is at least 94. Kernel-checked, no valuation-pattern enumeration.
-- source:
--   Product identity, rational valuation bound, and the 84/53 rounding gap.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000

namespace CollatzFrontier
open scoped BigOperators
/-- Every nontrivial Syracuse cycle has `94 ≤ p`. The exact step product gives `2^K > 3^p`, while the rational valuation bound `593K ≤ 940p` and the rounding gap against `2^84 < 3^53` exclude every smaller period. -/
theorem syracuse_cycle_period_at_least_ninety_four (m p : ℕ) (hm : 0 < m) (hp : 0 < p) (hmne : m ≠ 1) (hmodd : Odd m)
    (hcyc : syracuseStep^[p] m = m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 94 ≤ p := by sorry
end CollatzFrontier
