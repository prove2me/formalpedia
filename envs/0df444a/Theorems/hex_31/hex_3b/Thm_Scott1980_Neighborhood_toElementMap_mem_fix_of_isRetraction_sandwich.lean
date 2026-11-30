-- Prove2me | Theorems.hex_31.hex_3b.Thm_Scott1980_Neighborhood_toElementMap_mem_fix_of_isRetraction_sandwich
-- name    : Scott1980.Neighborhood.toElementMap_mem_fix_of_isRetraction_sandwich
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:56:08.681728+00:00
-- url     : https://prove2.me/theorems/313bbb93-3942-5243-964a-b6943cde4418
-- title:
--   Neighborhood: to Element Map mem fix of is Retraction sandwich
-- statement:
--   If `a` is idempotent and `f = a∘g∘a` for *some* `g`, then `a(f(z)) = f(z)` for *every* `z` —
--   i.e. any map "sandwiched" between two copies of an idempotent `a` always lands in `Fix(a)`,
--   regardless of what `g` is. (General form of the pattern behind Exercise 8.26's
--   `translateApp_hasType`, but derived automatically rather than assumed as a hypothesis.)
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L211-L214
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L211-L214

import Definitions.hex_d4.hex_22.Def_Scott1980_Neighborhood_Exercise826
import Definitions.hex_fb.hex_5c.Def_Scott1980_Neighborhood_Exercise821
import Definitions.hex_42.hex_84.Def_Scott1980_Neighborhood_Exercise827
import Theorems.hex_18.hex_f1.Thm_Domain_Recursive_REPred_comp
import Theorems.hex_32.hex_59.Thm_Domain_Recursive_RecDecidable_comp

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.toElementMap_mem_fix_of_isRetraction_sandwich {a g : ApproximableMap U U}
    (ha : IsRetraction a) (z : U.Element) :
    a.toElementMap ((a.comp (g.comp a)).toElementMap z) = (a.comp (g.comp a)).toElementMap z := by sorry
