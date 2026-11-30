-- Prove2me | Theorems.hex_01.hex_b1.Thm_Scott1980_Neighborhood_Sub8_6_toElementMap_subApprox_comp
-- name    : Scott1980.Neighborhood.Sub8_6.toElementMap_subApprox_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:41:52.08056+00:00
-- url     : https://prove2.me/theorems/01b11608-ac1a-5751-a254-010e638b451e
-- title:
--   Sub8 6: to Element Map sub Approx comp
-- statement:
--   The Sub8 6 construction uses the to Element Map sub Approx comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem86.lean#L358-L362
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem86.lean#L358-L362

import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_d3.hex_d2.Def_Scott1980_Neighborhood_Exercise213
import Definitions.hex_fa.hex_3f.Def_Scott1980_Neighborhood_Proposition611
import Definitions.hex_30.hex_7d.Def_Scott1980_Neighborhood_Theorem86
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u
variable {α : Type u} {E : NeighborhoodSystem α}
open Scott1980.Neighborhood.Sub8_6

theorem Scott1980.Neighborhood.Sub8_6.toElementMap_subApprox_comp (φ : (funSpace E E).Element) :
    (subApprox.comp subApprox).toElementMap φ = subApprox.toElementMap φ := by sorry
