-- Prove2me | Theorems.hex_2a.hex_52.Thm_Scott1980_Neighborhood_principal_le_of_mem
-- name    : Scott1980.Neighborhood.principal_le_of_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:22:21.769926+00:00
-- url     : https://prove2.me/theorems/2a52debd-79f6-59ff-a2d7-d2f7962a93e3
-- title:
--   Neighborhood: principal le of mem
-- statement:
--   A neighbourhood `Z` witnessing `y`'s membership is always a *lower bound* on `y`: `↑Z ⊑ y`.
--   The general form of `Basic.lean`'s remark that `⊥ = ↑Δ` is least: any witnessed `↑Z` sits below
--   the element it witnesses.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem85.lean#L105-L107
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem85.lean#L105-L107

import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u
variable {α : Type u} {E : NeighborhoodSystem α}
variable {γ : Type u} {V : NeighborhoodSystem γ}

theorem Scott1980.Neighborhood.principal_le_of_mem {y : V.Element} {Z : Set γ} (hZ : y.mem Z) :
    V.principal (y.sub hZ) ≤ y := by sorry
