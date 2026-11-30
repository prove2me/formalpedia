-- Prove2me | Theorems.hex_47.hex_4c.Thm_Scott1980_Neighborhood_subsystem_isEffectivelyGiven_of_isEffectivelyGiven
-- name    : Scott1980.Neighborhood.subsystem_isEffectivelyGiven_of_isEffectivelyGiven
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:20:37.836115+00:00
-- url     : https://prove2.me/theorems/474c9b6f-0157-5705-b841-9ffd0d397672
-- title:
--   Neighborhood: subsystem is Effectively Given of is Effectively Given
-- statement:
--   **Exercise 8.15, first half.** If `D` is effectively given, there is an effectively given
--   neighbourhood system (`SubD P`, on tokens `List ℕ`) whose elements are order-isomorphic to
--   `{D' ∣ D' ◁ D}` — a *direct*, choice-free construction (Subgoals 1–4), unlike the classical route
--   through `Exercise222.reprIso` (`Proposition611.subsystemReprIso`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise815.lean#L680-L684
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise815.lean#L680-L684

import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_7b.hex_48.Def_Scott1980_Neighborhood_Definition610
import Definitions.hex_fa.hex_3f.Def_Scott1980_Neighborhood_Proposition611
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_90.hex_63.Def_Scott1980_Neighborhood_Exercise714
import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Definitions.hex_42.hex_41.Def_Scott1980_Neighborhood_Exercise815
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α}

theorem Scott1980.Neighborhood.subsystem_isEffectivelyGiven_of_isEffectivelyGiven (hD : D.IsEffectivelyGiven) :
    ∃ V : NeighborhoodSystem (List ℕ), V.IsEffectivelyGiven ∧
      Nonempty (V.Element ≃o {D' : NeighborhoodSystem α // D' ◁ D}) := by sorry
