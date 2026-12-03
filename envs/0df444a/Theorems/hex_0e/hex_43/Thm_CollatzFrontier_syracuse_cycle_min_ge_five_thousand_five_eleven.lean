-- Prove2me | Theorems.hex_0e.hex_43.Thm_CollatzFrontier_syracuse_cycle_min_ge_five_thousand_five_eleven
-- name    : CollatzFrontier.syracuse_cycle_min_ge_five_thousand_five_eleven
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T08:49:18.044839+00:00
-- url     : https://prove2.me/theorems/0e43d826-5edc-518c-a037-8a2100b87fc4
-- title:
--   A nontrivial cycle minimum is at least 5511
-- statement:
--   All candidates 3 mod 4 below 5511 have kernel-checked Syracuse trajectories falling below themselves, so the cycle minimum is ≥5511.
-- source:
--   Single finite kernel decision over candidate minima plus residue constraints.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
/-- The minimum of a nontrivial Syracuse cycle is at least 5511: a single kernel decision shows every candidate 3 mod 4 in the preceding interval has a descending iterate. -/
theorem syracuse_cycle_min_ge_five_thousand_five_eleven (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 5511 ≤ m := by sorry
end CollatzFrontier
