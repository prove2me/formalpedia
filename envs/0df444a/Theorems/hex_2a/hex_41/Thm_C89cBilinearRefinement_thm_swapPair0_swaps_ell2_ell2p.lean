-- Prove2me | Theorems.hex_2a.hex_41.Thm_C89cBilinearRefinement_thm_swapPair0_swaps_ell2_ell2p
-- name    : C89cBilinearRefinement.thm_swapPair0_swaps_ell2_ell2p
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:23:51.387986+00:00
-- url     : https://prove2.me/theorems/2a413354-35ba-5765-8fbb-296b3ef63006
-- title:
--   Thm swap Pair0 swaps ell2 ell2p: Theorem 4d: swapPair0 (z_0 <-> z_1) swaps ell_2 <-> ell_2' identically for ALL m >= 2!
-- statement:
--   Theorem 4d: swapPair0 (z_0 <-> z_1) swaps ell_2 <-> ell_2' identically for ALL m >= 2!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `C89cBilinearRefinement.thm_swapPair0_swaps_ell2_ell2p` from `lean/C89cBilinearRefinement.lean` (`ARR-2026-017CHMFJMS9YM9BG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Rank-2 Bilinear Sign-Refinement of Elliptic Quadric Graphons and a New Upper Bound for the Ramsey Multiplicity Constant of K_6 (C_89c)", AIRR.SCIENCE record ARR-2026-017CHMFJMS9YM9BG, https://airr.science/papers/ARR-2026-017CHMFJMS9YM9BG/ — lean/C89cBilinearRefinement.lean#L390-L398

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement

theorem C89cBilinearRefinement.thm_swapPair0_swaps_ell2_ell2p (ps : List (Bool × Bool)) (zm2 zm1 : Bool) :
    ell2 (swapPair0 ps) zm2 zm1 = ell2p ps zm2 zm1 ∧
    ell2p (swapPair0 ps) zm2 zm1 = ell2 ps zm2 zm1 := by sorry
