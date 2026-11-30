-- Prove2me | Theorems.hex_16.hex_7c.Thm_Scott1980_Neighborhood_Theorem614_algHom_unique
-- name    : Scott1980.Neighborhood.Theorem614.algHom_unique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:40:17.00646+00:00
-- url     : https://prove2.me/theorems/167c218d-4450-579b-a5a0-821150172017
-- title:
--   Theorem614: alg Hom unique
-- statement:
--   **Uniqueness of strict homomorphisms out of `𝒟`.** Any two strict `T`-algebra homomorphisms from
--   the canonical solution into the same algebra are equal.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem614.lean#L592-L595
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem614.lean#L592-L595

import Definitions.hex_b9.hex_48.Def_Scott1980_Neighborhood_Definition613
import Definitions.hex_34.hex_44.Def_Scott1980_Neighborhood_Theorem69
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_66.hex_a0.Def_Scott1980_Neighborhood_Theorem614
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise510
universe w
open Scott1980.Neighborhood.Theorem614
variable {α : Type w}

theorem Scott1980.Neighborhood.Theorem614.algHom_unique (s : Setup.{w}) (hΓ : ∀ X, s.Γ.mem X → X = s.Γ.master)
    (B : TAlgebra s.T) (g g' : AlgHom (colimAlg s) B)
    (hg : IsStrict g.hom) (hg' : IsStrict g'.hom) : g = g' := by sorry
