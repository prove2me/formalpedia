-- Prove2me | Theorems.hex_0f.hex_92.Thm_Scott1980_Neighborhood_NeighborhoodSystem_sSupDirected_le
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.sSupDirected_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:18:10.099051+00:00
-- url     : https://prove2.me/theorems/0f9265ff-1fd3-521f-a900-d8351facf1f9
-- title:
--   Neighborhood System: s Sup Directed le
-- statement:
--   The directed union is the least upper bound: an upper bound of every member dominates it.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Approximable.lean#L79-L83
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Approximable.lean#L79-L83

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic.Set
import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α β γ δ : Type*}
open Scott1980.Neighborhood.NeighborhoodSystem

theorem Scott1980.Neighborhood.NeighborhoodSystem.sSupDirected_le (V : NeighborhoodSystem α) (S : Set V.Element) (hne : S.Nonempty)
    (hdir : ∀ a ∈ S, ∀ b ∈ S, ∃ c ∈ S, a ≤ c ∧ b ≤ c) {y : V.Element}
    (hy : ∀ s ∈ S, s ≤ y) : V.sSupDirected S hne hdir ≤ y := by sorry
