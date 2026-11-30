-- Prove2me | Theorems.hex_3c.hex_4d.Thm_Scott1980_Neighborhood_Cofinite_le_ofExcluded_univ
-- name    : Scott1980.Neighborhood.Cofinite.le_ofExcluded_univ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:16:26.857136+00:00
-- url     : https://prove2.me/theorems/3c4d77a8-3824-568c-8094-1e6b11dfcf7f
-- title:
--   Cofinite: le of Excluded univ
-- statement:
--   Every filter is `⊑ ofExcluded ℕ` (the whole family `𝒟`; every cofinite `Y` has `Yᶜ ⊆ ℕ`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise116.lean#L150-L153
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise116.lean#L150-L153

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic
import Definitions.hex_8d.hex_dd.Def_Scott1980_Neighborhood_Exercise116
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Cofinite
open NeighborhoodSystem

theorem Scott1980.Neighborhood.Cofinite.le_ofExcluded_univ (x : cofiniteSystem.Element) :
    x ≤ ofExcluded Set.univ := by sorry
