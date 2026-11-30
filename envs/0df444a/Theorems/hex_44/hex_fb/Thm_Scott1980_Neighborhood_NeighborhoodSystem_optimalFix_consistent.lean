-- Prove2me | Theorems.hex_44.hex_fb.Thm_Scott1980_Neighborhood_NeighborhoodSystem_optimalFix_consistent
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.optimalFix_consistent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:18:20.979133+00:00
-- url     : https://prove2.me/theorems/44fb21c8-3f94-58bf-b1be-587a6da8e24d
-- title:
--   Neighborhood System: optimal Fix consistent
-- statement:
--   **Exercise 4.16 (Scott 1981, PRG-19).** `optimalFix S` is *consistent* with every member of `S`
--   (they share a common upper bound, namely `s` itself).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise416.lean#L77-L80
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise416.lean#L77-L80

import Definitions.hex_b9.hex_89.Def_Scott1980_Neighborhood_Exercise413
import Definitions.hex_9d.hex_e3.Def_Scott1980_Neighborhood_Exercise415
import Definitions.hex_8d.hex_b7.Def_Scott1980_Neighborhood_Exercise416
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.NeighborhoodSystem

theorem Scott1980.Neighborhood.NeighborhoodSystem.optimalFix_consistent (f : V.Element → V.Element) (hf : Monotone f) (S : Set V.Element)
    (hS : S.Nonempty) (hfix : ∀ s ∈ S, f s = s) {s : V.Element} (hs : s ∈ S) :
    ∃ ub, optimalFix f hf S hS hfix ≤ ub ∧ s ≤ ub := by sorry
