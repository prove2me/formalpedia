-- Prove2me | Theorems.hex_3b.hex_ef.Thm_CollatzFrontier_syracuse_cycle_valuation_sum_ge_period_plus_one
-- name    : CollatzFrontier.syracuse_cycle_valuation_sum_ge_period_plus_one
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-02T18:12:21.771714+00:00
-- url     : https://prove2.me/theorems/3bef653c-e288-53a3-9a72-30e64de240ca
-- title:
--   A nontrivial Syracuse cycle spends at least one extra two-adic valuation
-- statement:
--   For a minimum m of a nontrivial Syracuse cycle, each of the p states in a period contributes at least one factor of 2 to 3x+1, and the state entering the minimum contributes at least two. Hence the total 2-adic valuation over a period is at least p+1 — a quantitative structural constraint on nontrivial cycles.
-- source:
--   Structural corollary of the mod-4 classification and the minimum-predecessor lemma.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
open scoped BigOperators
/-- If the orbit from odd `m != 1` returns to `m` at step `i <= p` without ever dropping below `m`, then the total 2-adic valuation over one period of `p` states is at least `p + 1`. Structural: every state contributes at least one, and the predecessor of the minimum at least two. No enumeration. -/
theorem syracuse_cycle_valuation_sum_ge_period_plus_one (m p i : ℕ) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ k : ℕ, m ≤ syracuseStep^[k] m)
    (hi : 0 < i) (hip : i ≤ p) (hpred : syracuseStep^[i] m = m) :
    p + 1 ≤ ∑ k ∈ Finset.range p, (3 * syracuseStep^[k] m + 1).factorization 2 := by sorry
end CollatzFrontier
