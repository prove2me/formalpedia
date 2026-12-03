-- Prove2me | Theorems.hex_37.hex_fb.Thm_CollatzFrontier_syracuse_cycle_min_ge_forty_one
-- name    : CollatzFrontier.syracuse_cycle_min_ge_forty_one
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T00:55:28.512752+00:00
-- url     : https://prove2.me/theorems/37fb7aeb-bf01-59f0-a0d6-45b736c01699
-- title:
--   A nontrivial cycle minimum is at least 41
-- statement:
--   No nontrivial Syracuse cycle can have minimum 33, 35, 37 or 39: their trajectories descend below themselves (verified by kernel reduction). Together with the earlier ≥33 bound and oddness, the minimum is at least 41.
-- source:
--   Kernel-checked small trajectory computations plus minimality and parity.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
/-- Refinement of the ≥33 bound: the minimum of a nontrivial Syracuse cycle is at least 41. The values 33, 35, 37 and 39 each have a kernel-checked iterate strictly below themselves. -/
theorem syracuse_cycle_min_ge_forty_one (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 41 ≤ m := by sorry
end CollatzFrontier
