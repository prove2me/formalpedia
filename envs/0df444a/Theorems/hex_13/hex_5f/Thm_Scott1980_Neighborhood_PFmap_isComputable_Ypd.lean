-- Prove2me | Theorems.hex_13.hex_5f.Thm_Scott1980_Neighborhood_PFmap_isComputable_Ypd
-- name    : Scott1980.Neighborhood.PFmap_isComputable_Ypd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:44:09.412691+00:00
-- url     : https://prove2.me/theorems/135f2a08-56d5-4a6b-869e-6468f18ff33c
-- title:
--   Neighborhood: PFmap is Computable Ypd
-- statement:
--   **Exercise 7.19 (Scott's first question) — `ℙf` is computable when `f` is.** Stated at the level
--   of the `ℙ𝒟`-codes of Proposition 7.10 (`Y_c = ⋃_{a∈dl c} ↓Xₐ`): the relation `(ℙf).rel (Y_c) (Y_d)`
--   is recursively enumerable in `(c, d)`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise719.lean#L310-L321
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise719.lean#L310-L321

import Definitions.hex_d8.hex_05.Def_Scott1980_Neighborhood_Proposition710
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_8e.hex_2f.Def_Scott1980_Neighborhood_Exercise719
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*}
variable {V : NeighborhoodSystem α} {W : NeighborhoodSystem β} {U : NeighborhoodSystem γ}

theorem Scott1980.Neighborhood.PFmap_isComputable_Ypd (P : ComputablePresentation V) (Q : ComputablePresentation W)
    {f : ApproximableMap V W} (hf : IsComputableMap P Q f) :
    REPred₂ (fun c d => (PFmap f).rel (V.Ypd P c) (W.Ypd Q d)) := by sorry
