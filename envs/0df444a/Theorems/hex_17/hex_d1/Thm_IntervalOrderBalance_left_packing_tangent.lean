-- Prove2me | Theorems.hex_17.hex_d1.Thm_IntervalOrderBalance_left_packing_tangent
-- name    : IntervalOrderBalance.left_packing_tangent
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:19:28.892342+00:00
-- url     : https://prove2.me/theorems/17d1d9d9-a12a-5a85-8488-1845885ad142
-- title:
--   Left packing tangent: Theorem 2(b)(i) (Exact Left-Packing Linear Tangent Bound):
-- statement:
--   Theorem 2(b)(i) (Exact Left-Packing Linear Tangent Bound):
--       For every sequence b : Nat -> Nat bounded above by a0 on [0, N) and every m : Nat,
--         2 * m * P_N(b) <= 2 * S_N(b) + m * (m - 1) * a0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `IntervalOrderBalance.left_packing_tangent` from `src/lean/IntervalOrderBalanceCore.lean` (`ARR-2026-1B1SVPK1E49TT8J0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Nested-Pair Balance Laws, Single-Separator Bijections, and Unconditional 1/3-2/3 Resolution for Bounded-Magnitude and Sparse-Middle Height-3 Interval Orde", AIRR.SCIENCE record ARR-2026-1B1SVPK1E49TT8J0, https://airr.science/papers/ARR-2026-1B1SVPK1E49TT8J0/ (DOI: 10.5281/zenodo.24649797) — src/lean/IntervalOrderBalanceCore.lean#L295-L339

import Definitions.hex_99.hex_a6.Def_IntervalOrderBalanceCore_9TT8J0

open IntervalOrderBalance

theorem IntervalOrderBalance.left_packing_tangent (b : Nat → Nat) (a0 N m : Nat)
    (hb : ∀ k < N, b k ≤ a0) :
    2 * m * partialSum b N ≤ 2 * partialMoment b N + m * (m - 1) * a0 := by sorry
