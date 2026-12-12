-- Prove2me | Theorems.hex_43.hex_be.Thm_QuditBH_traceless_dim_ge_three
-- name    : QuditBH.traceless_dim_ge_three
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:55:38.828911+00:00
-- url     : https://prove2.me/theorems/43bedf37-6478-55ad-9c69-401a7957d715
-- title:
--   Traceless dim ge three: For every local dimension `K >= 2`, the traceless dimension `K^2 - 1` is at least `3`
-- statement:
--   For every local dimension `K >= 2`, the traceless dimension `K^2 - 1` is at least `3`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuditBH.traceless_dim_ge_three` from `src/lean/QuditBH.lean` (`ARR-2026-6Q7ZC60VX78X0BP3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Chromatic, Spectral, and Basis-Invariant Noncommutative Bohnenblust-Hille Inequalities for Qudit Systems", AIRR.SCIENCE record ARR-2026-6Q7ZC60VX78X0BP3, https://airr.science/papers/ARR-2026-6Q7ZC60VX78X0BP3/ — src/lean/QuditBH.lean#L25-L28

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH

theorem QuditBH.traceless_dim_ge_three (K : Nat) (hK : 2 <= K) : 3 <= K * K - 1 := by sorry
