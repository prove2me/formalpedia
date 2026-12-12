-- Prove2me | Theorems.hex_23.hex_86.Thm_C89cBilinearRefinement_thm_C4_universal_red_blue_separation
-- name    : C89cBilinearRefinement.thm_C4_universal_red_blue_separation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:26:39.513171+00:00
-- url     : https://prove2.me/theorems/2386c36b-ae1a-5cea-9ce1-1d944712a148
-- title:
--   Thm C4 universal red blue separation: Auxiliary lemma: Given any 4-cycle (y1, y3, z1, z3) in F_m with y1 ^ z1 = y3 ^ z3,
-- statement:
--   Auxiliary lemma: Given any 4-cycle (y1, y3, z1, z3) in F_m with y1 ^ z1 = y3 ^ z3,
--       express ell2(dx) and ell2(dy) via the four F_m memberships to prove BOTH exact sign theorems!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `C89cBilinearRefinement.thm_C4_universal_red_blue_separation` from `lean/C89cBilinearRefinement.lean` (`ARR-2026-017CHMFJMS9YM9BG`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Rank-2 Bilinear Sign-Refinement of Elliptic Quadric Graphons and a New Upper Bound for the Ramsey Multiplicity Constant of K_6 (C_89c)", AIRR.SCIENCE record ARR-2026-017CHMFJMS9YM9BG, https://airr.science/papers/ARR-2026-017CHMFJMS9YM9BG/ — lean/C89cBilinearRefinement.lean#L220-L340

import Definitions.hex_96.hex_f9.Def_C89cBilinearRefinement_9YM9BG

open C89cBilinearRefinement

theorem C89cBilinearRefinement.thm_C4_universal_red_blue_separation
    (py1 py3 pz1 pz3 : List (Bool × Bool))
    (y1_2 y1_1 y3_2 y3_1 z1_2 z1_1 z3_2 z3_1 : Bool)
    (hne : py1 ≠ [])
    (hl13 : py1.length = py3.length)
    (hl1z1 : py1.length = pz1.length)
    (hl1z3 : py1.length = pz3.length)
    (hy1 : inF py1 y1_2 y1_1 = true)
    (hy3 : inF py3 y3_2 y3_1 = true)
    (hz1 : inF pz1 z1_2 z1_1 = true)
    (hz3 : inF pz3 z3_2 z3_1 = true)
    (hcyc_p : xorPairs py1 pz1 = xorPairs py3 pz3)
    (hcyc_2 : xor y1_2 z1_2 = xor y3_2 z3_2)
    (hcyc_1 : xor y1_1 z1_1 = xor y3_1 z3_1) :
    let dx_p := xorPairs py1 pz1
    let dx_2 := xor y1_2 z1_2
    let dx_1 := xor y1_1 z1_1
    let dy_p := xorPairs py1 py3
    let dy_2 := xor y1_2 y3_2
    let dy_1 := xor y1_1 y3_1
    (Q_ell dx_p dx_2 dx_1 = true → Q_ell dy_p dy_2 dy_1 = true →
      B_rank2 dx_p dx_2 dx_1 dy_p dy_2 dy_1 = true) ∧
    (Q_ell dx_p dx_2 dx_1 = false → Q_ell dy_p dy_2 dy_1 = false →
      B_rank2 dx_p dx_2 dx_1 dy_p dy_2 dy_1 = false) := by sorry
