-- Prove2me | Theorems.hex_41.hex_3d.Thm_Scott1980_Neighborhood_interList_mem_of_stepFun_nonempty
-- name    : Scott1980.Neighborhood.interList_mem_of_stepFun_nonempty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:11:04.229012+00:00
-- url     : https://prove2.me/theorems/413d15e7-86ba-5748-b79f-d2dcb45d68f1
-- title:
--   Neighborhood: inter List mem of step Fun nonempty
-- statement:
--   **Proposition 3.9(i) (Scott 1981, PRG-19), forward direction — choice-free.** If the
--   function-space neighbourhood `stepFun L` is non-empty, then for every selection `sub ⊑ L` whose
--   inputs admit a common lower neighbourhood `Z ∈ 𝒟₀`, the intersection of the selected outputs is a
--   neighbourhood of `𝒟₁`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L101-L107
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L101-L107

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.interList_mem_of_stepFun_nonempty {L : List (Set α × Set β)}
    (h : (stepFun L : Set (ApproximableMap V₀ V₁)).Nonempty) {sub : List (Set α × Set β)}
    (hsub : sub.Sublist L) {Z : Set α} (hZ : V₀.mem Z) (hZle : ∀ p ∈ sub, Z ⊆ p.1) :
    V₁.mem (interList V₁.master (sub.map Prod.snd)) := by sorry
