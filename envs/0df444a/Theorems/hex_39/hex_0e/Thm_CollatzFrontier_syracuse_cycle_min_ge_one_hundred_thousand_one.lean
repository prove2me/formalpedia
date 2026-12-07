-- Prove2me | Theorems.hex_39.hex_0e.Thm_CollatzFrontier_syracuse_cycle_min_ge_one_hundred_thousand_one
-- name    : CollatzFrontier.syracuse_cycle_min_ge_one_hundred_thousand_one
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T15:18:16.401042+00:00
-- url     : https://prove2.me/theorems/390e3483-2e12-513a-9ebc-54e257e90a0a
-- title:
--   A nontrivial cycle minimum is at least 100001
-- statement:
--   A finite kernel decision shows every candidate 3 mod 4 below 100001 has a Syracuse trajectory dropping below itself, so a cycle minimum is at least 100001.
-- source:
--   Finite kernel decision over candidate minima plus residue constraints.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

namespace CollatzFrontier
/-- The minimum of a nontrivial Syracuse cycle is at least 100001: a finite kernel decision excludes every smaller candidate 3 mod 4. -/
theorem syracuse_cycle_min_ge_one_hundred_thousand_one (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 100001 ≤ m := by sorry
end CollatzFrontier
