-- Prove2me | Theorems.hex_0d.hex_15.Thm_Scott1980_Neighborhood_Exercise511_component_map
-- name    : Scott1980.Neighborhood.Exercise511.component_map
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:04:31.989896+00:00
-- url     : https://prove2.me/theorems/0d152bb1-a642-5431-a129-589bef542a4e
-- title:
--   Exercise511: component map
-- statement:
--   **Exercise 5.11 (Scott 1981, PRG-19).** The `n`-th component of `map(s, x)` is `(component s n)(x)`,
--   i.e. `map(⟨fₙ⟩, x) = ⟨fₙ(x)⟩ₙ`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise511.lean#L201-L216
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise511.lean#L201-L216

import Definitions.hex_9c.hex_19.Def_Scott1980_Neighborhood_Exercise316
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_c6.hex_18.Def_Scott1980_Neighborhood_Exercise511
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise511
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.Exercise511.component_map (x : V.Element) :
    ∀ (n : ℕ) (s : (iterSys (funSpace V V)).Element),
      component ((mapMap V).toElementMap (pair s x)) n =
        (toApproxMap (component s n)).toElementMap x := by sorry
