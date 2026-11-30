-- Prove2me | Theorems.hex_1f.hex_12.Thm_Scott1980_Neighborhood_piD_rel_iff
-- name    : Scott1980.Neighborhood.piD_rel_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:57:55.697896+00:00
-- url     : https://prove2.me/theorems/1f123300-2148-5188-b9ad-ff978d9108c4
-- title:
--   Neighborhood: pi D rel iff
-- statement:
--   **Exercise 8.27(b)(2)(a).** `(piD d).rel X W` reduces to a literal membership test — the direct
--   specialization of `curry_rel` (`FunctionSpace.lean`), no new proof needed.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L492-L495
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L492-L495

import Definitions.hex_d4.hex_22.Def_Scott1980_Neighborhood_Exercise826
import Definitions.hex_fb.hex_5c.Def_Scott1980_Neighborhood_Exercise821
import Definitions.hex_42.hex_84.Def_Scott1980_Neighborhood_Exercise827
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.piD_rel_iff (d : ApproximableMap U U) {X W : Set (ApproximableMap U U)} :
    (piD d).rel X W ↔ ∃ hX : (funSpace U U).mem X, (funSpace U U).mem W ∧
      gSection (piDUncurried d) hX ∈ W := by sorry
