-- Prove2me | Theorems.hex_11.hex_f5.Thm_C89cBilinearRefinement_thm_swapPair0_preserves_inF
-- name    : C89cBilinearRefinement.thm_swapPair0_preserves_inF
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:23:38.51969+00:00
-- url     : https://prove2.me/theorems/11f5bfa4-d24b-5cd1-87ba-a354a824164e
-- title:
--   Thm swap Pair0 preserves in F: Theorem 4c: swapPair0 (z_0 <-> z_1) preserves the fractional cut inF for ALL m >= 2!
-- statement:
--   Theorem 4c: swapPair0 (z_0 <-> z_1) preserves the fractional cut inF for ALL m >= 2!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `C89cBilinearRefinement.thm_swapPair0_preserves_inF` from `lean/C89cBilinearRefinement.lean` (`ARR-2026-017CHMFJMS9YM9BG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Rank-2 Bilinear Sign-Refinement of Elliptic Quadric Graphons and a New Upper Bound for the Ramsey Multiplicity Constant of K_6 (C_89c)", AIRR.SCIENCE record ARR-2026-017CHMFJMS9YM9BG, https://airr.science/papers/ARR-2026-017CHMFJMS9YM9BG/ — lean/C89cBilinearRefinement.lean#L380-L388

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement

theorem C89cBilinearRefinement.thm_swapPair0_preserves_inF (ps : List (Bool × Bool)) (zm2 zm1 : Bool) :
    inF (swapPair0 ps) zm2 zm1 = inF ps zm2 zm1 := by sorry
