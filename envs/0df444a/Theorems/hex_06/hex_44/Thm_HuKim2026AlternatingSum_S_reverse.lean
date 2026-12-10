-- Prove2me | Theorems.hex_06.hex_44.Thm_HuKim2026AlternatingSum_S_reverse
-- name    : HuKim2026AlternatingSum.S_reverse
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:55:15.549751+00:00
-- url     : https://prove2.me/theorems/06440c82-3525-50ed-903c-953a20c9b1e8
-- title:
--   Section 5: reversing the order of summation
-- statement:
--   For m >= 1, S_m(f) = (-1)^(m-1) S_m(f(m - 1 - x)).
-- source:
--   S. Hu and M.-S. Kim, Two endpoints of an alternating sum, arXiv:2612.13144 (2026), Section 5

import Definitions.hex_d8.hex_cc.Def_HuKim2026AlternatingSum_Defs
import Mathlib

namespace HuKim2026AlternatingSum

open Polynomial Finset Filter Topology

theorem S_reverse (f : ℚ[X]) (m : ℕ) (hm : 1 ≤ m) :
    S m f = (-1) ^ (m - 1) * S m (f.comp (C ((m : ℚ) - 1) - X)) := by
  sorry

end HuKim2026AlternatingSum
