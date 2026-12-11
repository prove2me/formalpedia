-- Prove2me | Theorems.hex_47.hex_b8.Thm_CardinCollinsNagatsu2026_ex_disjoint_pair
-- name    : CardinCollinsNagatsu2026.ex_disjoint_pair
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:27:33.392559+00:00
-- url     : https://prove2.me/theorems/47b83d7e-424e-57ba-926b-15cf56971ed0
-- title:
--   Example: E([s_11 s_22][s_33 s_44])
-- statement:
--   For N >= 4, E([s_11 s_22][s_33 s_44]) = 2(2N-3)/(N^2 (N-3)(N-2)(N-1)^2).
-- source:
--   Y. Cardin, B. Collins and M. Nagatsu, Moments of centered monomials in random permutation matrices, arXiv:2612.13224v1 (2026), Section 2.2, Example (label ex:disjoint-pair)

import Definitions.hex_fc.hex_c4.Def_CardinCollinsNagatsu2026_Defs
import Mathlib

namespace CardinCollinsNagatsu2026

open Finset

theorem ex_disjoint_pair {N : ℕ} (hN : 4 ≤ N) :
    permExp N (fun g =>
      centered N (monomial (({(0, 0), (1, 1)} : Finset (Fin 4 × Fin 4)).image
        (fun p => (Fin.castLE hN p.1, Fin.castLE hN p.2)))) g *
      centered N (monomial (({(2, 2), (3, 3)} : Finset (Fin 4 × Fin 4)).image
        (fun p => (Fin.castLE hN p.1, Fin.castLE hN p.2)))) g) =
      2 * (2 * (N : ℝ) - 3) /
        ((N : ℝ) ^ 2 * ((N : ℝ) - 3) * ((N : ℝ) - 2) * ((N : ℝ) - 1) ^ 2) := by sorry

end CardinCollinsNagatsu2026
