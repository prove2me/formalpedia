-- Prove2me | Theorems.hex_3f.hex_2a.Thm_Scott1980_Neighborhood_NeighborhoodSystem_bracket_inter_nonempty_iff
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.bracket_inter_nonempty_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:29:34.620131+00:00
-- url     : https://prove2.me/theorems/3f2a542d-d6b1-5ede-8346-cf8b0f6ceb7d
-- title:
--   Neighborhood System: bracket inter nonempty iff
-- statement:
--   **Theorem 1.10 (2).** `X, Y` are consistent in `𝒟` (have a common lower bound `Z ∈ 𝒟`,
--   `Z ⊆ X ∩ Y`) iff `[X] ∩ [Y] ≠ ∅`. `→` uses `↑Z` (which lies in both `[X]` and `[Y]`); `←` reads a
--   witness off any common element.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem110.lean#L88-L96
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem110.lean#L88-L96

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Definitions.hex_35.hex_fd.Def_Scott1980_Neighborhood_Theorem110
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.NeighborhoodSystem.bracket_inter_nonempty_iff {X Y : Set α} (hX : V.mem X) (hY : V.mem Y) :
    (V.bracket X ∩ V.bracket Y).Nonempty ↔ ∃ Z, V.mem Z ∧ Z ⊆ X ∩ Y := by sorry
