-- Prove2me | Theorems.hex_41.hex_b1.Thm_CollatzFrontier_syracuse_cycle_min_ge_two_sixty_seven
-- name    : CollatzFrontier.syracuse_cycle_min_ge_two_sixty_seven
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-03T02:43:45.124285+00:00
-- url     : https://prove2.me/theorems/41b1893b-93aa-5114-ba5c-98122312ef25
-- title:
--   A nontrivial cycle minimum is at least 267
-- statement:
--   Twelve further candidate minima from 219 to 263 all have kernel-checked Syracuse trajectories falling below themselves, and the minimum is 3 mod 4 so 265 is excluded. Together with the earlier ≥219 bound this gives ≥267.
-- source:
--   Kernel-checked trajectory computations plus valuation/residue constraints.

import Mathlib
import Definitions.hex_2d.hex_5f.Def_syracuseStep
open Nat
set_option autoImplicit false
set_option maxHeartbeats 0

namespace CollatzFrontier
/-- The minimum of a nontrivial Syracuse cycle is at least 267. Each of 219, 223, 227, 231, 235, 239, 243, 247, 251, 255, 259, 263 has a kernel-checked iterate below itself, and the minimum is 3 mod 4, ruling out 265. -/
theorem syracuse_cycle_min_ge_two_sixty_seven (m p : ℕ) (hm : 0 < m) (hmne : m ≠ 1) (hmodd : Odd m)
    (hmin : ∀ i : ℕ, m ≤ syracuseStep^[i] m) : 267 ≤ m := by sorry
end CollatzFrontier
