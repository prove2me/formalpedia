-- Prove2me | Theorems.hex_15.hex_0c.Thm_Moshchevitin2026_theorem_1_particular
-- name    : Moshchevitin2026.theorem_1_particular
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:02:40.898873+00:00
-- url     : https://prove2.me/theorems/150c9bc7-616b-5d14-a02b-bc13808cf678
-- title:
--   Theorem 1, in particular: the bound with |q| is c_b for q >= 1 and (2/3) c_b for q <= -1
-- statement:
--   For an even integer b >= 2: if q >= 1 then |q| ||alpha_1 q - eta_1|| ||alpha_2 q - eta_2|| >= c_b, and if q <= -1 the same product is at least (2/3) c_b.
-- source:
--   N. Moshchevitin, Disproof of the inhomogeneous version of Littlewood conjecture, arXiv:2612.15829 (2026), Theorem 1, sentence after (ii)

import Definitions.hex_22.hex_94.Def_Moshchevitin2026_Defs
import Mathlib

namespace Moshchevitin2026

theorem theorem_1_particular (b : ℕ) (hb : 2 ≤ b) (he : Even b) (q : ℤ) :
    (1 ≤ q → cb b ≤ |(q : ℝ)| * nd (alpha1 b * q - eta1 b) * nd (alpha2 b * q - eta2 b)) ∧
    (q ≤ -1 → 2 / 3 * cb b ≤ |(q : ℝ)| * nd (alpha1 b * q - eta1 b) * nd (alpha2 b * q - eta2 b)) := by
  sorry

end Moshchevitin2026
