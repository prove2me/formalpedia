-- Prove2me | Theorems.hex_03.hex_66.Thm_Tarlowski2026_density_sub_two
-- name    : Tarlowski2026.density_sub_two
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T01:17:45.00916+00:00
-- url     : https://prove2.me/theorems/0366b0c9-cc86-5774-b12a-f5c1b4ac1a9a
-- title:
--   Digit level: {n : s_b(n+b-2) >= s_b(n)} has density 2/b for b >= 3
-- statement:
--   For b >= 3, the set of n whose digit sum does not drop when b-2 is added has asymptotic density 2/b (units digit 0 or 1).
-- source:
--   D. Tarłowski, Cusick's Sum-of-Digits Inequality Characterizes Base Two, arXiv:2612.12249 (2026), Proof of Theorem 1.1

import Definitions.hex_a2.hex_bb.Def_Tarlowski2026_Defs
import Mathlib

namespace Tarlowski2026

open Filter Topology

theorem density_sub_two (b : ℕ) (hb : 3 ≤ b) :
    HasDensity {n | 0 ≤ delta b (b - 2) n} (2 / b) := by
  sorry

end Tarlowski2026
