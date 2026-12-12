-- Prove2me | Theorems.hex_38.hex_3e.Thm_IntervalOrderBalance_nested_balance_one_third
-- name    : IntervalOrderBalance.nested_balance_one_third
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:18:11.990078+00:00
-- url     : https://prove2.me/theorems/383e686c-165f-5631-b892-7ae74eaf71cb
-- title:
--   Nested balance one third: Theorem 2(c)(i) (Sharp Nested-Pair 1/3 Theorem at delta <= 2/3 — ZERO case splits!):
-- statement:
--   Theorem 2(c)(i) (Sharp Nested-Pair 1/3 Theorem at delta <= 2/3 — ZERO case splits!):
--       From a0*Sm <= Pm^2, Pp*(Pp+a0) <= 2*a0*Sp, and 3*(Sp - Sm) <= 2*(Pp + Pm),
--       the single identity 6*Pm*(Pm - a0) >= 0 forces Pp + Pm <= 3 * Pm.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `IntervalOrderBalance.nested_balance_one_third` from `src/lean/IntervalOrderBalanceCore.lean` (`ARR-2026-1B1SVPK1E49TT8J0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Nested-Pair Balance Laws, Single-Separator Bijections, and Unconditional 1/3-2/3 Resolution for Bounded-Magnitude and Sparse-Middle Height-3 Interval Orde", AIRR.SCIENCE record ARR-2026-1B1SVPK1E49TT8J0, https://airr.science/papers/ARR-2026-1B1SVPK1E49TT8J0/ (DOI: 10.5281/zenodo.24649797) — src/lean/IntervalOrderBalanceCore.lean#L409-L455

import Definitions.hex_99.hex_a6.Def_IntervalOrderBalanceCore_9TT8J0

open IntervalOrderBalance

theorem IntervalOrderBalance.nested_balance_one_third (a0 Pm Pp Sm Sp : Int)
    (ha0 : 0 < a0)
    (hPm : a0 ≤ Pm)
    (hSm : a0 * Sm ≤ Pm * Pm)
    (hSp : Pp * (Pp + a0) ≤ 2 * a0 * Sp)
    (hgap : 3 * (Sp - Sm) ≤ 2 * (Pp + Pm)) :
    Pp + Pm ≤ 3 * Pm := by sorry
