-- Prove2me | Theorems.hex_33.hex_7c.Thm_QuditBH_sumDiffSq_eq
-- name    : QuditBH.sumDiffSq_eq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:56:47.263273+00:00
-- url     : https://prove2.me/theorems/337cdfbc-6d18-5b66-9d01-dfc9ad7403ba
-- title:
--   Sum Diff Sq eq (ARR-2026-6Q7ZC60VX78X0BP3)
-- statement:
--   Formalized theorem `QuditBH.sumDiffSq_eq` from **Sharp Chromatic, Spectral, and Basis-Invariant Noncommutative Bohnenblust-Hille Inequalities for Qudit Systems** (`ARR-2026-6Q7ZC60VX78X0BP3`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/QuditBH.lean` (`ARR-2026-6Q7ZC60VX78X0BP3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Chromatic, Spectral, and Basis-Invariant Noncommutative Bohnenblust-Hille Inequalities for Qudit Systems", AIRR.SCIENCE record ARR-2026-6Q7ZC60VX78X0BP3, https://airr.science/papers/ARR-2026-6Q7ZC60VX78X0BP3/ — src/lean/QuditBH.lean#L205-L220

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH

theorem QuditBH.sumDiffSq_eq (x : Int) : ∀ (xs : List Int),
    sumDiffSq x xs = (xs.length : Int) * (x * x) - 2 * (x * listSum xs) + listSumSq xs := by sorry
