-- Prove2me | Theorems.hex_23.hex_4c.Thm_QuditBH_oddEdgeColor_lt
-- name    : QuditBH.oddEdgeColor_lt
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:55:55.261588+00:00
-- url     : https://prove2.me/theorems/234c33d9-26ba-5071-b2b4-fd8ba4469c31
-- title:
--   Odd Edge Color lt: Every odd color class has range strictly below `K`
-- statement:
--   Every odd color class has range strictly below `K`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuditBH.oddEdgeColor_lt` from `src/lean/QuditBH.lean` (`ARR-2026-6Q7ZC60VX78X0BP3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Chromatic, Spectral, and Basis-Invariant Noncommutative Bohnenblust-Hille Inequalities for Qudit Systems", AIRR.SCIENCE record ARR-2026-6Q7ZC60VX78X0BP3, https://airr.science/papers/ARR-2026-6Q7ZC60VX78X0BP3/ — src/lean/QuditBH.lean#L65-L67

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH

theorem QuditBH.oddEdgeColor_lt (K u v : Nat) (hK : 0 < K) : oddEdgeColor K u v < K := by sorry
