-- Prove2me | Theorems.hex_0d.hex_80.Thm_Scott1980_Neighborhood_translateAbs_idMap
-- name    : Scott1980.Neighborhood.translateAbs_idMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:19:31.076412+00:00
-- url     : https://prove2.me/theorems/0d809930-be25-42e9-94e8-c116899aed4a
-- title:
--   Neighborhood: translate Abs id Map
-- statement:
--   **A sanity check: the identity abstraction translates to the identity, and the recipe applied
--   to `body = id` (the trivial "translation" of a bare variable `σ = x`) already has the right type
--   for free** — `translateAbs a b (idMap E) = b∘a`, matching that a bare variable of type `D_a` fed
--   through the `a`-then-`b` sandwich needs no further work. Included as a `0`-th case of the
--   induction discussed above (the base case: variables).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise826.lean#L146-L148
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise826.lean#L146-L148

import Definitions.hex_df.hex_33.Def_Scott1980_Neighborhood_Proposition810b
import Definitions.hex_d4.hex_22.Def_Scott1980_Neighborhood_Exercise826
import Theorems.hex_18.hex_f1.Thm_Domain_Recursive_REPred_comp
import Theorems.hex_32.hex_59.Thm_Domain_Recursive_RecDecidable_comp

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u
variable {α : Type u} {E : NeighborhoodSystem α}

theorem Scott1980.Neighborhood.translateAbs_idMap {a b : ApproximableMap E E} : translateAbs a b (idMap E) = b.comp a := by sorry
