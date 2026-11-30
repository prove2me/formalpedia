-- Prove2me | Theorems.hex_2d.hex_8e.Thm_Scott1980_Neighborhood_interFrom_mem_of_witness
-- name    : Scott1980.Neighborhood.interFrom_mem_of_witness
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:08:50.147799+00:00
-- url     : https://prove2.me/theorems/2d8eaba0-e042-5a0c-9a39-18f17434dcca
-- title:
--   Neighborhood: inter From mem of witness
-- statement:
--   A finite running intersection with a neighbourhood inside it is itself a neighbourhood.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L254-L263
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem75.lean#L254-L263

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_f7.hex_08.Def_Scott1980_Neighborhood_Theorem74
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable (P₀ : ComputablePresentation V₀) (P₁ : ComputablePresentation V₁)
variable {V : NeighborhoodSystem α} (P : ComputablePresentation V)

theorem Scott1980.Neighborhood.interFrom_mem_of_witness {A : Set α} {js : List ℕ} {Z : Set α}
    (hZ : V.mem Z) (hZsub : Z ⊆ interFrom P A js) (hA : V.mem A) :
    V.mem (interFrom P A js) := by sorry
