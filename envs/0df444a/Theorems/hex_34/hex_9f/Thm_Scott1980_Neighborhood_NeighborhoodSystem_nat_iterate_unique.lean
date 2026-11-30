-- Prove2me | Theorems.hex_34.hex_9f.Thm_Scott1980_Neighborhood_NeighborhoodSystem_nat_iterate_unique
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.nat_iterate_unique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:14:40.007126+00:00
-- url     : https://prove2.me/theorems/349fc22b-f9b9-583f-b26c-3df8ea73c44d
-- title:
--   Neighborhood System: nat iterate unique
-- statement:
--   **Exercise 4.13(4) (Scott 1981, PRG-19).** Specializing 4.13(3) to the structured set
--   `⟨ℕ, 0, ⁺⟩`: the *unique* function `s` with `s(0) = 0` and `s(n⁺) = (s n)⁺` is the identity. This
--   is the iteration `n ↦ fⁿ` underlying Theorem 4.1, now justified without circularity.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise413.lean#L119-L124
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise413.lean#L119-L124

import Definitions.hex_64.hex_f6.Def_Scott1980_Neighborhood_Exercise118
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_b9.hex_89.Def_Scott1980_Neighborhood_Exercise413
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.NeighborhoodSystem

theorem Scott1980.Neighborhood.NeighborhoodSystem.nat_iterate_unique {s : ℕ → ℕ} (h0 : s 0 = 0) (hsucc : ∀ n, s (n + 1) = s n + 1) :
    ∀ n, s n = n := by sorry
