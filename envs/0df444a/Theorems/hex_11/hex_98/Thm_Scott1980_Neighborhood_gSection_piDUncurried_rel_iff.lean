-- Prove2me | Theorems.hex_11.hex_98.Thm_Scott1980_Neighborhood_gSection_piDUncurried_rel_iff
-- name    : Scott1980.Neighborhood.gSection_piDUncurried_rel_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:57:56.481676+00:00
-- url     : https://prove2.me/theorems/1198baff-8e9d-5efc-a8ab-23c399d78e4a
-- title:
--   Neighborhood: g Section pi DUncurried rel iff
-- statement:
--   **Exercise 8.27(b)(2)(b).** `gSection (piDUncurried d) hX`'s own relation, fully unwound to a
--   closed elementwise formula in terms of the already-proven closed form `piDApply` (built, in its
--   own proof, purely from `subU`'s and `d`'s `toElementMap` actions plus `evalMap_apply`): reduce via
--   `gSection_rel` to `(piDUncurried d).rel (prodNbhd X Y) Z`, then via `rel_iff_mem_principal` +
--   `pair_principal_eq_principal_prodNbhd` to the element pair `pair (principal hX) (principal hY)`,
--   then read off `toElementMap_piDUncurried`/`toElementMap_piDApply`. This is the "unwind `piD d`'s
--   neighbourhood relation" content of Exercise 8.27(b)(2).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L504-L511
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L504-L511

import Definitions.hex_d4.hex_22.Def_Scott1980_Neighborhood_Exercise826
import Definitions.hex_fb.hex_5c.Def_Scott1980_Neighborhood_Exercise821
import Definitions.hex_42.hex_84.Def_Scott1980_Neighborhood_Exercise827
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.gSection_piDUncurried_rel_iff (d : ApproximableMap U U)
    {X : Set (ApproximableMap U U)} (hX : (funSpace U U).mem X) {Y Z : Set ℚ} (hY : U.mem Y) :
    (gSection (piDUncurried d) hX).rel Y Z ↔
      ((piDApply d (toApproxMap ((funSpace U U).principal hX))).toElementMap
        (U.principal hY)).mem Z := by sorry
