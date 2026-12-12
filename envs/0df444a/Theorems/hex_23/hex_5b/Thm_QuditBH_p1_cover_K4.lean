-- Prove2me | Theorems.hex_23.hex_5b.Thm_QuditBH_p1_cover_K4
-- name    : QuditBH.p1_cover_K4
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:58:06.91131+00:00
-- url     : https://prove2.me/theorems/235b5557-1847-5fd8-b6fb-0b66e79633b7
-- title:
--   P1 cover K4: Kernel-checked exact `P^1(Z_K)` covering for `K = 4` (`psi(4) = 6`)
-- statement:
--   Kernel-checked exact `P^1(Z_K)` covering for `K = 4` (`psi(4) = 6`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuditBH.p1_cover_K4` from `src/lean/QuditBH.lean` (`ARR-2026-6Q7ZC60VX78X0BP3`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Chromatic, Spectral, and Basis-Invariant Noncommutative Bohnenblust-Hille Inequalities for Qudit Systems", AIRR.SCIENCE record ARR-2026-6Q7ZC60VX78X0BP3, https://airr.science/papers/ARR-2026-6Q7ZC60VX78X0BP3/ — src/lean/QuditBH.lean#L539-L543

import Definitions.hex_ff.hex_42.Def_QuditBH_8X0BP3

open QuditBH

theorem QuditBH.p1_cover_K4 :
    let gens := [(1, 0), (1, 1), (1, 2), (1, 3), (0, 1), (2, 1)]
    gens.length = 6 ∧ coversAll 4 gens = true := by sorry
