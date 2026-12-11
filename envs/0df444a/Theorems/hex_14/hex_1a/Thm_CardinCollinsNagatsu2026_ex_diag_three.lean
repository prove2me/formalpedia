-- Prove2me | Theorems.hex_14.hex_1a.Thm_CardinCollinsNagatsu2026_ex_diag_three
-- name    : CardinCollinsNagatsu2026.ex_diag_three
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:26:53.943847+00:00
-- url     : https://prove2.me/theorems/141a675b-73d3-56e7-aaab-1d49e2c76742
-- title:
--   a_3(N) = 4/(N^3(N-1)(N-2))
-- statement:
--   For N >= 3, a_3(N) = 4/(N^3 (N-1)(N-2)).
-- source:
--   Y. Cardin, B. Collins and M. Nagatsu, Moments of centered monomials in random permutation matrices, arXiv:2612.13224v1 (2026), Section 4.1 (Singleton blocks and the transition)

import Definitions.hex_fc.hex_c4.Def_CardinCollinsNagatsu2026_Defs
import Mathlib

namespace CardinCollinsNagatsu2026

open Finset

theorem ex_diag_three {N : ℕ} (hN : 3 ≤ N) :
    diagMoment N 3 = 4 / ((N : ℝ) ^ 3 * ((N : ℝ) - 1) * ((N : ℝ) - 2)) := by sorry

end CardinCollinsNagatsu2026
