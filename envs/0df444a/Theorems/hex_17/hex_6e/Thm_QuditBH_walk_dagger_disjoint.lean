-- Prove2me | Theorems.hex_17.hex_6e.Thm_QuditBH_walk_dagger_disjoint
-- name    : QuditBH.walk_dagger_disjoint
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:57:30.83679+00:00
-- url     : https://prove2.me/theorems/176ea796-ed56-5543-9b2a-f0f87433d675
-- title:
--   Walk dagger disjoint: Universal Heisenberg-Weyl support disjointness of `U_{K,d}` and `U_{K,d}^dagger`
-- statement:
--   Universal Heisenberg-Weyl support disjointness of `U_{K,d}` and `U_{K,d}^dagger`
--       for ALL `K >= 3`: since `1 mod K != (K - 1) mod K`, the auxiliary clock factors
--       `Z^1` and `(Z^1)^dagger = Z^{K-1}` are strictly distinct for every `K >= 3`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuditBH.walk_dagger_disjoint` from `src/lean/QuditBH.lean` (`ARR-2026-6Q7ZC60VX78X0BP3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Chromatic, Spectral, and Basis-Invariant Noncommutative Bohnenblust-Hille Inequalities for Qudit Systems", AIRR.SCIENCE record ARR-2026-6Q7ZC60VX78X0BP3, https://airr.science/papers/ARR-2026-6Q7ZC60VX78X0BP3/ — src/lean/QuditBH.lean#L449-L455

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH

theorem QuditBH.walk_dagger_disjoint (K : Nat) (hK : 3 <= K) :
    1 % K ≠ (K - 1) % K := by sorry
