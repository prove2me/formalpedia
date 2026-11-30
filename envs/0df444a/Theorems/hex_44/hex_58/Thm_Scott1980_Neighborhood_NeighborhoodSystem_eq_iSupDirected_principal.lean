-- Prove2me | Theorems.hex_44.hex_58.Thm_Scott1980_Neighborhood_NeighborhoodSystem_eq_iSupDirected_principal
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.eq_iSupDirected_principal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:23:44.244967+00:00
-- url     : https://prove2.me/theorems/445862e0-7742-516f-8704-b43037838334
-- title:
--   Neighborhood System: eq i Sup Directed principal
-- statement:
--   The Neighborhood System construction uses the eq i Sup Directed principal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise213.lean#L111-L121
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise213.lean#L111-L121

import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_16.hex_43.Def_Scott1980_Neighborhood_Exercise122
import Definitions.hex_d3.hex_d2.Def_Scott1980_Neighborhood_Exercise213
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
universe u
variable {α : Type u} {β : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
open Scott1980.Neighborhood.NeighborhoodSystem

theorem Scott1980.Neighborhood.NeighborhoodSystem.eq_iSupDirected_principal (x : V₀.Element) :
    x = iSupDirected (fun i : {X : Set α // x.mem X} => V₀.principal (x.sub i.2))
      (principalFamily_directed x) := by sorry
