-- Prove2me | Theorems.hex_47.hex_a9.Thm_Scott1980_Neighborhood_phi_spec
-- name    : Scott1980.Neighborhood.phi_spec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:54:09.14842+00:00
-- url     : https://prove2.me/theorems/47a9b513-f115-57e5-8c6b-9250030ea874
-- title:
--   Neighborhood: phi spec
-- statement:
--   **Theorem 2.7 defining equation: `e(↑X) = ↑φ(X)`.**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise214.lean#L54-L56
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise214.lean#L54-L56

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Definitions.hex_e3.hex_93.Def_Scott1980_Neighborhood_Exercise214
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.phi_spec (e : V₀.Element ≃o V₁.Element) {X : Set α} (hX : V₀.mem X) :
    e (V₀.principal hX) = V₁.principal (phi_mem e hX) := by sorry
