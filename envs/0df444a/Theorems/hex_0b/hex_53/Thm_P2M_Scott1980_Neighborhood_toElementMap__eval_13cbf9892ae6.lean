-- Prove2me | Theorems.hex_0b.hex_53.Thm_P2M_Scott1980_Neighborhood_toElementMap__eval_13cbf9892ae6
-- name    : P2M_Scott1980_Neighborhood_toElementMap__eval_13cbf9892ae6
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:36:49.579259+00:00
-- url     : https://prove2.me/theorems/0b5395ec-e8d8-5c7d-9137-99a6cca844cf
-- title:
--   P2 M Scott1980 Neighborhood to Element Map  eval 13cbf9892ae6: P2 M Scott1980 Neighborhood to Element Map  eval 13cbf9892ae6
-- statement:
--   **Theorem 3.11(i) (Scott 1981, PRG-19).** `eval(f, x) = f(x)` (with the filter `φ` viewed as
--   the map `toApproxMap φ` via Theorem 3.10).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/FunctionSpace.lean#L579-L591
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/FunctionSpace.lean#L579-L591

import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_00.hex_03.Def_Scott1980_Neighborhood_Exercise127
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable {V₂ : NeighborhoodSystem γ}

theorem P2M_Scott1980_Neighborhood_toElementMap__eval_13cbf9892ae6 (φ : (funSpace V₁ V₂).Element) (x : V₁.Element) :
    (eval V₁ V₂).toElementMap₂ φ x = (toApproxMap φ).toElementMap x := by sorry

alias «Scott1980».«Neighborhood».«toElementMap₂_eval» := P2M_Scott1980_Neighborhood_toElementMap__eval_13cbf9892ae6
