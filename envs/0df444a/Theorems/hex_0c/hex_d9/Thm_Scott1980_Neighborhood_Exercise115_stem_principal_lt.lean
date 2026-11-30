-- Prove2me | Theorems.hex_0c.hex_d9.Thm_Scott1980_Neighborhood_Exercise115_stem_principal_lt
-- name    : Scott1980.Neighborhood.Exercise115.stem_principal_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:16:03.604325+00:00
-- url     : https://prove2.me/theorems/0cd929de-1ad0-53e5-beea-d7966f247b4a
-- title:
--   Exercise115: stem principal lt
-- statement:
--   A strict step between principal filters of `stem`: `Y ⊊ X` (proper) gives `↑X ⊏ ↑Y`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise115.lean#L201-L206
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise115.lean#L201-L206

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_f4.hex_2c.Def_Scott1980_Neighborhood_Exercise115
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise115
open Scott1980.Neighborhood NeighborhoodSystem

theorem Scott1980.Neighborhood.Exercise115.stem_principal_lt {X Y : Set ℕ} (hX : stem.mem X) (hY : stem.mem Y)
    (hYX : Y ⊆ X) (hne : X ≠ Y) : stem.principal hX < stem.principal hY := by sorry
