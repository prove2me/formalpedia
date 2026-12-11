-- Prove2me | Theorems.hex_21.hex_5e.Thm_CardinCollinsNagatsu2026_singleton_first_correction
-- name    : CardinCollinsNagatsu2026.singleton_first_correction
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:29:14.185066+00:00
-- url     : https://prove2.me/theorems/215e6386-b62a-5eb7-a7e4-3f5732d151e3
-- title:
--   The first correction to a_k/ã_k
-- statement:
--   For fixed k >= 2, a_k(N)/ã_k(N) = 1 + p_k/N + O(N^{-2}), with p_k = (2/9)k^3 - (1/12)k^2 - (2/9)k for even k and p_k = (2/27)k^3 + (5/36)k^2 - (11/270)k - 23/180 for odd k.
-- source:
--   Y. Cardin, B. Collins and M. Nagatsu, Moments of centered monomials in random permutation matrices, arXiv:2612.13224v1 (2026), Section 4.1, Proposition (label eq:singleton-first-correction)

import Definitions.hex_fc.hex_c4.Def_CardinCollinsNagatsu2026_Defs
import Mathlib

namespace CardinCollinsNagatsu2026

open Finset

theorem singleton_first_correction (k : ℕ) (hk : 2 ≤ k) :
    ∃ C : ℝ, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      |diagMoment N k / aTilde N k - 1 -
          (if Even k then 2 / 9 * (k : ℝ) ^ 3 - 1 / 12 * (k : ℝ) ^ 2 - 2 / 9 * k
            else 2 / 27 * (k : ℝ) ^ 3 + 5 / 36 * (k : ℝ) ^ 2 - 11 / 270 * k - 23 / 180) / N|
        ≤ C / (N : ℝ) ^ 2 := by sorry

end CardinCollinsNagatsu2026
