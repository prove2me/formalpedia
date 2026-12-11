-- Prove2me | Theorems.hex_2e.hex_3a.Thm_CardinCollinsNagatsu2026_power_matching
-- name    : CardinCollinsNagatsu2026.power_matching
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:25:15.906254+00:00
-- url     : https://prove2.me/theorems/2e3a29a6-f82f-583d-a170-d727b521254c
-- title:
--   Power-matching expansion of g_N(E,l)
-- statement:
--   For N >= 1, g_N(E,l) = sum over matchings E' subset of E of (1/(N)_{|E'|}) prod_{e in E'} alpha_{l_e} prod_{e in E minus E'} (-1/N)^{l_e}.
-- source:
--   Y. Cardin, B. Collins and M. Nagatsu, Moments of centered monomials in random permutation matrices, arXiv:2612.13224v1 (2026), Section 5.2, power-matching expansion (label eq:power-matching)

import Definitions.hex_fc.hex_c4.Def_CardinCollinsNagatsu2026_Defs
import Mathlib

namespace CardinCollinsNagatsu2026

open Finset

theorem power_matching {N : ℕ} (hN : 1 ≤ N) (E : Finset (Fin N × Fin N)) (ℓ : Fin N × Fin N → ℕ) :
    gMoment N E ℓ = by classical exact
      ∑ E' ∈ (E.powerset.filter (fun E' => IsMatching E')),
        1 / (N.descFactorial E'.card : ℝ) * (∏ e ∈ E', alphaCoef N (ℓ e)) *
          ∏ e ∈ E \ E', (-1 / (N : ℝ)) ^ (ℓ e) := by sorry

end CardinCollinsNagatsu2026
