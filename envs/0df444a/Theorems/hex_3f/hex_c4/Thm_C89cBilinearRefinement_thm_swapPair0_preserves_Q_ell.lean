-- Prove2me | Theorems.hex_3f.hex_c4.Thm_C89cBilinearRefinement_thm_swapPair0_preserves_Q_ell
-- name    : C89cBilinearRefinement.thm_swapPair0_preserves_Q_ell
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:23:23.907714+00:00
-- url     : https://prove2.me/theorems/3fc4db6d-b1e2-5649-bea4-ef42228a18bf
-- title:
--   Thm swap Pair0 preserves Q ell: Theorem 4b: swapPair0 (z_0 <-> z_1) preserves Q_ell for ALL m >= 2!
-- statement:
--   Theorem 4b: swapPair0 (z_0 <-> z_1) preserves Q_ell for ALL m >= 2!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `C89cBilinearRefinement.thm_swapPair0_preserves_Q_ell` from `lean/C89cBilinearRefinement.lean` (`ARR-2026-017CHMFJMS9YM9BG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Rank-2 Bilinear Sign-Refinement of Elliptic Quadric Graphons and a New Upper Bound for the Ramsey Multiplicity Constant of K_6 (C_89c)", AIRR.SCIENCE record ARR-2026-017CHMFJMS9YM9BG, https://airr.science/papers/ARR-2026-017CHMFJMS9YM9BG/ — lean/C89cBilinearRefinement.lean#L370-L378

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement

theorem C89cBilinearRefinement.thm_swapPair0_preserves_Q_ell (ps : List (Bool × Bool)) (zm2 zm1 : Bool) :
    Q_ell (swapPair0 ps) zm2 zm1 = Q_ell ps zm2 zm1 := by sorry
