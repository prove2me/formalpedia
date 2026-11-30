-- Prove2me | Theorems.hex_3f.hex_c1.Thm_Scott1980_Neighborhood_fix_eq_fixElement_bigPsi
-- name    : Scott1980.Neighborhood.fix_eq_fixElement_bigPsi
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:54:50.337973+00:00
-- url     : https://prove2.me/theorems/3fc10f37-1197-5feb-acd5-83fa1feddef6
-- title:
--   Neighborhood: fix eq fix Element big Psi
-- statement:
--   **Exercise 4.9 (Scott 1981, PRG-19).** `fix = fix(Ψ)`: `fix` is the least fixed point of `Ψ`,
--   i.e. coincides with Theorem 4.1's canonical least fixed point `fixElement Ψ`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise409.lean#L98-L102
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise409.lean#L98-L102

import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_4c.hex_fa.Def_Scott1980_Neighborhood_Exercise409
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*}

theorem Scott1980.Neighborhood.fix_eq_fixElement_bigPsi (V : NeighborhoodSystem α) :
    toFilter (fixMap V) = (bigPsi V).fixElement := by sorry
