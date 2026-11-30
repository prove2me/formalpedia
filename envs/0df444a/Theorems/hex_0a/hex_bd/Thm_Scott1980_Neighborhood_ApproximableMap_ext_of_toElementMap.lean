-- Prove2me | Theorems.hex_0a.hex_bd.Thm_Scott1980_Neighborhood_ApproximableMap_ext_of_toElementMap
-- name    : Scott1980.Neighborhood.ApproximableMap.ext_of_toElementMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:34:47.631558+00:00
-- url     : https://prove2.me/theorems/0abdb6c7-76a9-48e1-8c57-f23ee6473d54
-- title:
--   Approximable Map: ext of to Element Map
-- statement:
--   **Proposition 2.2(iv) (Scott 1981, PRG-19).** Two approximable maps are *identical as relations*
--   iff they induce the same elementwise function: `(∀ x, f(x) = g(x)) ⟹ f = g`. For neighbourhoods `X`
--   the relation is read off `f(↑X)` (`rel_iff_mem_principal`); off `𝒟₀` both relations are empty.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Approximable.lean#L168-L176
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Approximable.lean#L168-L176

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic.Set
import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α β γ δ : Type*}
open Scott1980.Neighborhood.ApproximableMap
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}

theorem Scott1980.Neighborhood.ApproximableMap.ext_of_toElementMap {f g : ApproximableMap V₀ V₁}
    (h : ∀ x, f.toElementMap x = g.toElementMap x) : f = g := by sorry
