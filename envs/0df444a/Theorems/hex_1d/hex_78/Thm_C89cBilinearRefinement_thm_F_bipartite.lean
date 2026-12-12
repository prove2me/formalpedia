-- Prove2me | Theorems.hex_1d.hex_78.Thm_C89cBilinearRefinement_thm_F_bipartite
-- name    : C89cBilinearRefinement.thm_F_bipartite
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:21:49.730011+00:00
-- url     : https://prove2.me/theorems/1d7889c1-6b11-5ecf-9bf1-c3614d1a64ac
-- title:
--   Thm F bipartite: Theorem 2 (Universal Bipartiteness of F_m): Every z in F_m (m >= 2) has beta_m(z) = true
-- statement:
--   Theorem 2 (Universal Bipartiteness of F_m): Every z in F_m (m >= 2) has beta_m(z) = true.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `C89cBilinearRefinement.thm_F_bipartite` from `lean/C89cBilinearRefinement.lean` (`ARR-2026-017CHMFJMS9YM9BG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Rank-2 Bilinear Sign-Refinement of Elliptic Quadric Graphons and a New Upper Bound for the Ramsey Multiplicity Constant of K_6 (C_89c)", AIRR.SCIENCE record ARR-2026-017CHMFJMS9YM9BG, https://airr.science/papers/ARR-2026-017CHMFJMS9YM9BG/ — lean/C89cBilinearRefinement.lean#L132-L138

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement

theorem C89cBilinearRefinement.thm_F_bipartite (a0 b0 : Bool) (rest : List (Bool × Bool)) (zm2 zm1 : Bool)
    (hF : inF ((a0, b0) :: rest) zm2 zm1 = true) : beta ((a0, b0) :: rest) zm2 zm1 = true := by sorry
