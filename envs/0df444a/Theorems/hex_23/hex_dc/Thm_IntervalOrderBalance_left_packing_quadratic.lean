-- Prove2me | Theorems.hex_23.hex_dc.Thm_IntervalOrderBalance_left_packing_quadratic
-- name    : IntervalOrderBalance.left_packing_quadratic
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:19:34.902262+00:00
-- url     : https://prove2.me/theorems/23dc89ef-c786-54cc-83a9-ad6df3c547a0
-- title:
--   Left packing quadratic: Theorem 2(b)(ii) (Zero-Loss Quadratic Left-Packing Bound):
-- statement:
--   Theorem 2(b)(ii) (Zero-Loss Quadratic Left-Packing Bound):
--       For any bounded sequence with a0 > 0, P >= 0 satisfying all integer linear tangents,
--         P * (P + a0) <= 2 * a0 * S   (with ZERO -a0^2/8 loss!).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `IntervalOrderBalance.left_packing_quadratic` from `src/lean/IntervalOrderBalanceCore.lean` (`ARR-2026-1B1SVPK1E49TT8J0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Nested-Pair Balance Laws, Single-Separator Bijections, and Unconditional 1/3-2/3 Resolution for Bounded-Magnitude and Sparse-Middle Height-3 Interval Orde", AIRR.SCIENCE record ARR-2026-1B1SVPK1E49TT8J0, https://airr.science/papers/ARR-2026-1B1SVPK1E49TT8J0/ (DOI: 10.5281/zenodo.24649797) — src/lean/IntervalOrderBalanceCore.lean#L366-L405

import Definitions.hex_99.hex_a6.Def_IntervalOrderBalanceCore_9TT8J0

open IntervalOrderBalance

theorem IntervalOrderBalance.left_packing_quadratic (a0 P S : Int) (ha0 : 0 < a0) (hP : 0 ≤ P)
    (htan : ∀ m : Int, 0 ≤ m → 2 * m * P ≤ 2 * S + m * (m - 1) * a0) :
    P * (P + a0) ≤ 2 * a0 * S := by sorry
