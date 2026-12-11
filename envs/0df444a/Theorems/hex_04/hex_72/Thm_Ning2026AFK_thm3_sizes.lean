-- Prove2me | Theorems.hex_04.hex_72.Thm_Ning2026AFK_thm3_sizes
-- name    : Ning2026AFK.thm3_sizes
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:18:35.776392+00:00
-- url     : https://prove2.me/theorems/047295f6-a741-508c-af62-ae59465664f4
-- title:
--   Theorem 3: size arithmetic
-- statement:
--   For each family, size minus five times order equals $t-5$, and size exceeds five times order iff $t\ge6$.
-- source:
--   B. Ning, Counterexamples to the Alon-Friedland-Kalai conjecture, arXiv:2612.06621v1 (2026), After Theorem 3

import Definitions.hex_7b.hex_97.Def_Ning2026AFK_Defs
import Mathlib

namespace Ning2026AFK

theorem thm3_sizes (t : ℕ) :
    ((221 * t : ℤ) - 5 * (44 * t + 1) = t - 5) ∧ ((2356 * t : ℤ) - 5 * (471 * t + 1) = t - 5) ∧
      ((2736 * t : ℤ) - 5 * (547 * t + 1) = t - 5) ∧ (5 * (44 * t + 1) < 221 * t ↔ 6 ≤ t) ∧
      (5 * (471 * t + 1) < 2356 * t ↔ 6 ≤ t) ∧ (5 * (547 * t + 1) < 2736 * t ↔ 6 ≤ t) := by sorry

end Ning2026AFK
