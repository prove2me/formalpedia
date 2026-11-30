-- Prove2me | Theorems.hex_1e.hex_69.Thm_Scott1980_Neighborhood_bExists_decodeList_re
-- name    : Scott1980.Neighborhood.bExists_decodeList_re
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:42:27.047137+00:00
-- url     : https://prove2.me/theorems/1e69cca2-0cd9-55ea-b620-846aeb292c17
-- title:
--   Neighborhood: b Exists decode List re
-- statement:
--   **Bounded `∃` over a coded list preserves recursive enumerability.** If `R` is r.e. then so is
--   `fun d a => ∃ b ∈ decodeList d, R a b`: project out `b` (`REPred.proj`) over the conjunction of the
--   *recursively decidable* membership `b ∈ decodeList d` with the r.e. body `R a b`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise719.lean#L264-L285
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise719.lean#L264-L285

import Definitions.hex_d8.hex_05.Def_Scott1980_Neighborhood_Proposition710
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_8e.hex_2f.Def_Scott1980_Neighborhood_Exercise719
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*}
variable {V : NeighborhoodSystem α} {W : NeighborhoodSystem β} {U : NeighborhoodSystem γ}

theorem Scott1980.Neighborhood.bExists_decodeList_re {R : ℕ → ℕ → Prop} (hR : REPred₂ R) :
    REPred₂ (fun d a => ∃ b ∈ decodeList d, R a b) := by sorry
