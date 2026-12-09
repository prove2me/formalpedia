-- Prove2me | Theorems.hex_04.hex_34.Thm_Ning2026AFK_units_zeroSumFree
-- name    : Ning2026AFK.units_zeroSumFree
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T17:17:09.900798+00:00
-- url     : https://prove2.me/theorems/0434ca24-37e6-5523-9795-f72f0fbd9043
-- title:
--   Lower bound: $k-1$ copies of each unit vector
-- statement:
--   In $(\mathbb Z/k\mathbb Z)^r$, the sequence with $k-1$ copies of each unit vector is zero-sumfree.
-- source:
--   B. Ning, Counterexamples to the Alon-Friedland-Kalai conjecture, arXiv:2612.06621v1 (2026), Section 2

import Definitions.hex_7b.hex_97.Def_Ning2026AFK_Defs
import Mathlib

namespace Ning2026AFK

theorem units_zeroSumFree (k r : ℕ) :
    ZeroSumFree (fun p : Fin r × Fin (k - 1) => (Pi.single p.1 1 : Fin r → ZMod k)) := by sorry

end Ning2026AFK
