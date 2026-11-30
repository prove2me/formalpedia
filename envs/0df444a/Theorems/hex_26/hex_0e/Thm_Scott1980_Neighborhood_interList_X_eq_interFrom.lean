-- Prove2me | Theorems.hex_26.hex_0e.Thm_Scott1980_Neighborhood_interList_X_eq_interFrom
-- name    : Scott1980.Neighborhood.interList_X_eq_interFrom
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:11:28.946352+00:00
-- url     : https://prove2.me/theorems/260e3059-c872-5439-8c64-2b85c879d9ee
-- title:
--   Neighborhood: inter List X eq inter From
-- statement:
--   `interList` over `js.map X` is the same set as the `interFrom`-chain over `js`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L541-L552
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L541-L552

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable (P₀ : ComputablePresentation V₀) (P₁ : ComputablePresentation V₁)

theorem Scott1980.Neighborhood.interList_X_eq_interFrom {V : NeighborhoodSystem α} (P : ComputablePresentation V)
    (js : List ℕ) : interList V.master (js.map (fun j => P.X j)) = interFrom P V.master js := by sorry
