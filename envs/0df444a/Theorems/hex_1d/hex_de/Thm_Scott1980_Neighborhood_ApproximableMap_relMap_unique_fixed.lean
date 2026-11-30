-- Prove2me | Theorems.hex_1d.hex_de.Thm_Scott1980_Neighborhood_ApproximableMap_relMap_unique_fixed
-- name    : Scott1980.Neighborhood.ApproximableMap.relMap_unique_fixed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:54:26.7558+00:00
-- url     : https://prove2.me/theorems/1dde106b-fe62-59ea-9813-9fcbc21b5dd0
-- title:
--   Approximable Map: rel Map unique fixed
-- statement:
--   **Exercise 4.10 (Scott 1981, PRG-19).** With `a = fix(f)`, the restricted map `f'` has *exactly
--   one* fixed point: the top element of `D_{fix f}`, namely `restrict (fix f)` of `fix f` itself. Every
--   `Dₐ`-fixed point `g` of `f'` satisfies `embed a g = fix f`, hence is this top element.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise410.lean#L197-L216
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise410.lean#L197-L216

import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_a6.hex_d2.Def_Scott1980_Neighborhood_Exercise410
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.ApproximableMap

theorem Scott1980.Neighborhood.ApproximableMap.relMap_unique_fixed (f : ApproximableMap V V)
    (ha : f.toElementMap f.fixElement = f.fixElement) (g : (relSystem f.fixElement).Element)
    (hg : (relMap f ha).toElementMap g = g) :
    g = restrict f.fixElement f.fixElement (le_refl _) := by sorry
