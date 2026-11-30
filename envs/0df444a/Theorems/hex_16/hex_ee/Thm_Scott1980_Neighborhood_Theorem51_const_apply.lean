-- Prove2me | Theorems.hex_16.hex_ee.Thm_Scott1980_Neighborhood_Theorem51_const_apply
-- name    : Scott1980.Neighborhood.Theorem51.const_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:44:10.951601+00:00
-- url     : https://prove2.me/theorems/16ee2b2b-edea-5286-a492-af54b6e3aa1e
-- title:
--   Theorem51: const apply
-- statement:
--   **Theorem 5.1, constant case (Scott 1981, PRG-19).** A constant `k` is interpreted by the
--   constant map, which is approximable with value `k`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem51.lean#L62-L63
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem51.lean#L62-L63

import Definitions.hex_f3.hex_d3.Def_Scott1980_Neighborhood_Table55
import Definitions.hex_87.hex_3e.Def_Scott1980_Neighborhood_Theorem51
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ δ : Type*}
  {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}
  {V₃ : NeighborhoodSystem δ}
open Scott1980.Neighborhood.Theorem51

theorem Scott1980.Neighborhood.Theorem51.const_apply (k : V₁.Element) (x : V₀.Element) :
    (constMap V₀ k).toElementMap x = k := by sorry
