-- Prove2me | Theorems.hex_43.hex_fe.Thm_Scott1980_Neighborhood_Exercise619_expHom_comp_expInv
-- name    : Scott1980.Neighborhood.Exercise619.expHom_comp_expInv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:33:40.005263+00:00
-- url     : https://prove2.me/theorems/43feea11-dfdf-5309-bce2-ebd5954b65bb
-- title:
--   Exercise619: exp Hom comp exp Inv
-- statement:
--   `i ∘ j = I_Exp` at the raw level (from the iso's `inv_hom_id`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise623.lean#L357-L360
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise623.lean#L357-L360

import Definitions.hex_fd.hex_e3.Def_Scott1980_Neighborhood_Exercise621
import Definitions.hex_34.hex_44.Def_Scott1980_Neighborhood_Theorem69
import Definitions.hex_dd.hex_4c.Def_Scott1980_Neighborhood_Exercise623
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB Scott1980.Neighborhood.Exercise510
open Scott1980.Neighborhood.Exercise619

theorem Scott1980.Neighborhood.Exercise619.expHom_comp_expInv (N : ScottSys) (hN : ([] : Str) ∈ N.sys.master) :
    (expHom N hN).comp (expInv N hN) = idMap (Exp N hN).sys := by sorry
