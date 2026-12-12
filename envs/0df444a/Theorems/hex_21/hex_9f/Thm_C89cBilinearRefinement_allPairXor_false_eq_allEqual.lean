-- Prove2me | Theorems.hex_21.hex_9f.Thm_C89cBilinearRefinement_allPairXor_false_eq_allEqual
-- name    : C89cBilinearRefinement.allPairXor_false_eq_allEqual
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:21:35.1528+00:00
-- url     : https://prove2.me/theorems/219f7f0c-05fd-5900-8f35-73cae033508a
-- title:
--   All Pair Xor false eq all Equal (ARR-2026-017CHMFJMS9YM9BG)
-- statement:
--   Formalized theorem `C89cBilinearRefinement.allPairXor_false_eq_allEqual` from **Universal Rank-2 Bilinear Sign-Refinement of Elliptic Quadric Graphons and a New Upper Bound for the Ramsey Multiplicity Constant of K_6 (C_89c)** (`ARR-2026-017CHMFJMS9YM9BG`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/C89cBilinearRefinement.lean` (`ARR-2026-017CHMFJMS9YM9BG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Rank-2 Bilinear Sign-Refinement of Elliptic Quadric Graphons and a New Upper Bound for the Ramsey Multiplicity Constant of K_6 (C_89c)", AIRR.SCIENCE record ARR-2026-017CHMFJMS9YM9BG, https://airr.science/papers/ARR-2026-017CHMFJMS9YM9BG/ — lean/C89cBilinearRefinement.lean#L109-L114

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement

theorem C89cBilinearRefinement.allPairXor_false_eq_allEqual :
    ∀ ps : List (Bool × Bool), allPairXor false ps = allEqual ps := by sorry
