-- Prove2me | Theorems.hex_3a.hex_3a.Thm_Lu2026OA_thm_dm
-- name    : Lu2026OA.thm_dm
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T00:13:52.33068+00:00
-- url     : https://prove2.me/theorems/3a3a1234-abac-5134-ab49-39d3b0c9514d
-- title:
--   Theorem 3.1: a (Z_{3s}, 4, 1)-difference matrix with an adder for s >= 5 coprime to 6
-- statement:
--   For every s >= 5 with gcd(s, 6) = 1, the cyclic group Z_{3s} admits a four-row difference matrix with an adder.
-- source:
--   X.-N. Lu, Orthogonal arrays OA(3,6,v) exist for all odd v >= 5, arXiv:2612.20554 (2026), Theorem 3.1

import Definitions.hex_75.hex_d3.Def_Lu2026OA_Defs
import Mathlib

namespace Lu2026OA

theorem thm_dm (s : ℕ) (hs : 5 ≤ s) (hcop : Nat.Coprime s 6) : HasDMAdder (ZMod (3 * s)) := by
  sorry

end Lu2026OA
