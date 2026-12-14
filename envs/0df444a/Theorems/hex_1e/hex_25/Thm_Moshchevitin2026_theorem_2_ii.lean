-- Prove2me | Theorems.hex_1e.hex_25.Thm_Moshchevitin2026_theorem_2_ii
-- name    : Moshchevitin2026.theorem_2_ii
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:04:59.30041+00:00
-- url     : https://prove2.me/theorems/1e25c168-71d2-5bbc-b9a4-b812b7cfb2f8
-- title:
--   Theorem 2 (ii): |q - 1/2| ||alpha_1 q - eta'_1|| ||alpha_2 q - eta'_2|| >= c'_b, and c'_b > 1/8 - 1/(4b)
-- statement:
--   For an even integer b >= 2 and every integer q, |q - 1/2| times ||alpha_1 q - eta'_1|| times ||alpha_2 q - eta'_2|| is at least c'_b = (b-1)(b^3-b^2-3)/(8 b^4), and c'_b > 1/8 - 1/(4b). The paper leaves the proof to the reader.
-- source:
--   N. Moshchevitin, Disproof of the inhomogeneous version of Littlewood conjecture, arXiv:2612.15829 (2026), Theorem 2 (ii)

import Definitions.hex_22.hex_94.Def_Moshchevitin2026_Defs
import Mathlib

namespace Moshchevitin2026

theorem theorem_2_ii (b : ℕ) (hb : 2 ≤ b) (he : Even b) :
    (∀ q : ℤ, cb' b ≤ |(q : ℝ) - 1 / 2| * nd (alpha1 b * q - eta1' b) * nd (alpha2 b * q - eta2' b)) ∧
      1 / 8 - 1 / (4 * (b : ℝ)) < cb' b := by
  sorry

end Moshchevitin2026
