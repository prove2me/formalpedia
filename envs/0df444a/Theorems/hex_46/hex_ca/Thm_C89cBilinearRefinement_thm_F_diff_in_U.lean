-- Prove2me | Theorems.hex_46.hex_ca.Thm_C89cBilinearRefinement_thm_F_diff_in_U
-- name    : C89cBilinearRefinement.thm_F_diff_in_U
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:26:09.748912+00:00
-- url     : https://prove2.me/theorems/46ca1749-7e51-5694-b535-da96231d4aee
-- title:
--   Thm F diff in U: Theorem 3 (Universal Difference Subspace Closure): u, v in F_m => u ^ v in U_m
-- statement:
--   Theorem 3 (Universal Difference Subspace Closure): u, v in F_m => u ^ v in U_m.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `C89cBilinearRefinement.thm_F_diff_in_U` from `lean/C89cBilinearRefinement.lean` (`ARR-2026-017CHMFJMS9YM9BG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Rank-2 Bilinear Sign-Refinement of Elliptic Quadric Graphons and a New Upper Bound for the Ramsey Multiplicity Constant of K_6 (C_89c)", AIRR.SCIENCE record ARR-2026-017CHMFJMS9YM9BG, https://airr.science/papers/ARR-2026-017CHMFJMS9YM9BG/ — lean/C89cBilinearRefinement.lean#L155-L173

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement

theorem C89cBilinearRefinement.thm_F_diff_in_U (ps1 ps2 : List (Bool × Bool)) (x2 x1 y2 y1 : Bool)
    (hlen : ps1.length = ps2.length)
    (h1 : inF ps1 x2 x1 = true) (h2 : inF ps2 y2 y1 = true) :
    inU (xorPairs ps1 ps2) (xor x2 y2) = true := by sorry
