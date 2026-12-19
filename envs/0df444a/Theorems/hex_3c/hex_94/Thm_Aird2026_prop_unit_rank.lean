-- Prove2me | Theorems.hex_3c.hex_94.Thm_Aird2026_prop_unit_rank
-- name    : Aird2026.prop_unit_rank
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T19:55:58.270412+00:00
-- url     : https://prove2.me/theorems/3c94c1d3-d67e-5476-a5fc-405c9c047c5a
-- title:
--   Proposition 2.3: the rank r(m) of the unit group of Z_m
-- statement:
--   For m >= 2: r(m) = omega(m) + 1 if 8 | m; r(m) = omega(m) if m is odd or 4 | m but 8 does not divide m; r(m) = omega(m) - 1 if 2 | m but 4 does not divide m.
-- source:
--   T. Aird, Minimum generating sets of matrix groups and monoids over finite integer rings, arXiv:2612.24475 (2026), Proposition 2.3

import Definitions.hex_67.hex_f2.Def_Aird2026_Defs
import Mathlib

namespace Aird2026

open Matrix
open scoped MatrixGroups

theorem prop_unit_rank (m : ℕ) (hm : 2 ≤ m) :
    unitRank m = if 8 ∣ m then omega m + 1
      else if ¬ 2 ∣ m ∨ (4 ∣ m ∧ ¬ 8 ∣ m) then omega m else omega m - 1 := by
  sorry

end Aird2026
