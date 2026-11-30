-- Prove2me | Theorems.hex_0e.hex_42.Thm_Scott1980_Neighborhood_NeighborhoodSystem_PDmem_finJoin
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.PDmem_finJoin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:03:35.774703+00:00
-- url     : https://prove2.me/theorems/0e42b984-bcca-5f3a-888d-dd25bba1c5c9
-- title:
--   Neighborhood System: PDmem fin Join
-- statement:
--   The Neighborhood System construction uses the PDmem fin Join property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition711.lean#L93-L98
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition711.lean#L93-L98

import Definitions.hex_d8.hex_05.Def_Scott1980_Neighborhood_Proposition710
import Mathlib.Tactic
import Definitions.hex_c2.hex_16.Def_Scott1980_Neighborhood_Definition711
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.NeighborhoodSystem.PDmem_finJoin {n : ℕ} (xs : Fin n → V.Element) {W : Set (Set α)} :
    (V.PDfinJoin n xs).mem W ↔
      if n = 0 then W = V.PowerDomain.master else V.PDmemFinJoin xs W := by sorry
