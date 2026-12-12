-- Prove2me | Theorems.hex_16.hex_3a.Thm_C89cBilinearRefinement_allPairXor_xorPairs
-- name    : C89cBilinearRefinement.allPairXor_xorPairs
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:21:55.806781+00:00
-- url     : https://prove2.me/theorems/163ada82-fbca-5152-9155-29353cd7a498
-- title:
--   All Pair Xor xor Pairs (ARR-2026-017CHMFJMS9YM9BG)
-- statement:
--   Formalized theorem `C89cBilinearRefinement.allPairXor_xorPairs` from **Universal Rank-2 Bilinear Sign-Refinement of Elliptic Quadric Graphons and a New Upper Bound for the Ramsey Multiplicity Constant of K_6 (C_89c)** (`ARR-2026-017CHMFJMS9YM9BG`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/C89cBilinearRefinement.lean` (`ARR-2026-017CHMFJMS9YM9BG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Rank-2 Bilinear Sign-Refinement of Elliptic Quadric Graphons and a New Upper Bound for the Ramsey Multiplicity Constant of K_6 (C_89c)", AIRR.SCIENCE record ARR-2026-017CHMFJMS9YM9BG, https://airr.science/papers/ARR-2026-017CHMFJMS9YM9BG/ — lean/C89cBilinearRefinement.lean#L140-L153

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement

theorem C89cBilinearRefinement.allPairXor_xorPairs :
    ∀ (ps1 ps2 : List (Bool × Bool)) (c1 c2 : Bool),
      ps1.length = ps2.length →
      allPairXor c1 ps1 = true →
      allPairXor c2 ps2 = true →
      allPairXor (xor c1 c2) (xorPairs ps1 ps2) = true := by sorry
