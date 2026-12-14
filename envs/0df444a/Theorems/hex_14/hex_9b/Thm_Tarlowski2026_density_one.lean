-- Prove2me | Theorems.hex_14.hex_9b.Thm_Tarlowski2026_density_one
-- name    : Tarlowski2026.density_one
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T01:17:57.62426+00:00
-- url     : https://prove2.me/theorems/149bf6f0-4567-5b4c-8dec-569e12ae5f7f
-- title:
--   Digit level: {n : s_b(n+1) >= s_b(n)} has density (b-1)/b for b >= 3
-- statement:
--   For b >= 3, the set of n whose digit sum does not drop when 1 is added has asymptotic density (b-1)/b.
-- source:
--   D. Tarłowski, Cusick's Sum-of-Digits Inequality Characterizes Base Two, arXiv:2612.12249 (2026), Section 1

import Definitions.hex_a2.hex_bb.Def_Tarlowski2026_Defs
import Mathlib

namespace Tarlowski2026

open Filter Topology

theorem density_one (b : ℕ) (hb : 3 ≤ b) :
    HasDensity {n | 0 ≤ delta b 1 n} (((b : ℝ) - 1) / b) := by
  sorry

end Tarlowski2026
