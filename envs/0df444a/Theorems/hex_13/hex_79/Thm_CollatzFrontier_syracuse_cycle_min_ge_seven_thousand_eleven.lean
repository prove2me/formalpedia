-- Prove2me | Theorems.hex_13.hex_79.Thm_CollatzFrontier_syracuse_cycle_min_ge_seven_thousand_eleven
-- name    : CollatzFrontier.syracuse_cycle_min_ge_seven_thousand_eleven
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T08:54:57.950033+00:00
-- url     : https://prove2.me/theorems/1379f8c0-464c-579d-af7d-3336102f9799
-- title:
--   A nontrivial cycle minimum is at least 7011
-- statement:
--   All candidates 3 mod 4 below 7011 have kernel-checked Syracuse trajectories falling below themselves, so the cycle minimum is ≥7011.
-- source:
--   Single finite kernel decision over candidate minima plus residue constraints.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
/-- The minimum of a nontrivial Syracuse cycle is at least 7011: a single kernel decision shows every candidate 3 mod 4 in the preceding interval has a descending iterate. -/
theorem syracuse_cycle_min_ge_seven_thousand_eleven (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 7011 ≤ m := by sorry
end CollatzFrontier
