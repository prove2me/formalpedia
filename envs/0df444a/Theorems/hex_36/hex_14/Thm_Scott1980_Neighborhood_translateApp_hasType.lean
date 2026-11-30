-- Prove2me | Theorems.hex_36.hex_14.Thm_Scott1980_Neighborhood_translateApp_hasType
-- name    : Scott1980.Neighborhood.translateApp_hasType
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:16:24.947127+00:00
-- url     : https://prove2.me/theorems/36142996-0d1c-507f-a777-efa4d63bb03e
-- title:
--   Neighborhood: translate App has Type
-- statement:
--   **The matching claim for application**: if `f` already "has the right type" (`f = b∘f∘a`) and
--   `x` already "has type `D_a`" (`a(x) = x`), then `f(x)` already "has type `D_b`" (`b(f(x)) = f(x)`).
--   Together with `translateAbs_sandwich`, this is the type-soundness invariant that both the
--   `λ`-abstraction and application clauses of the typed-to-untyped translation preserve.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise826.lean#L136-L139
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise826.lean#L136-L139

import Definitions.hex_df.hex_33.Def_Scott1980_Neighborhood_Proposition810b
import Definitions.hex_d4.hex_22.Def_Scott1980_Neighborhood_Exercise826
import Theorems.hex_18.hex_f1.Thm_Domain_Recursive_REPred_comp
import Theorems.hex_32.hex_59.Thm_Domain_Recursive_RecDecidable_comp

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u
variable {α : Type u} {E : NeighborhoodSystem α}

theorem Scott1980.Neighborhood.translateApp_hasType {a b f : ApproximableMap E E} (hsandwich : b.comp (f.comp a) = f)
    {x : E.Element} (hx : a.toElementMap x = x) :
    b.toElementMap (f.toElementMap x) = f.toElementMap x := by sorry
