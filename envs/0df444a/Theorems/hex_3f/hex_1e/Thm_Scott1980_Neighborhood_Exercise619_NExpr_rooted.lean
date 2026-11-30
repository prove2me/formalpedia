-- Prove2me | Theorems.hex_3f.hex_1e.Thm_Scott1980_Neighborhood_Exercise619_NExpr_rooted
-- name    : Scott1980.Neighborhood.Exercise619.NExpr_rooted
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:18:33.027321+00:00
-- url     : https://prove2.me/theorems/3f1ec86d-699f-5826-9102-a8f004964c3d
-- title:
--   Exercise619: NExpr rooted
-- statement:
--   The Exercise619 construction uses the NExpr rooted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise622.lean#L105-L105
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise622.lean#L105-L105

import Definitions.hex_fd.hex_e3.Def_Scott1980_Neighborhood_Exercise621
import Definitions.hex_6f.hex_e2.Def_Scott1980_Neighborhood_Exercise622
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise619

theorem Scott1980.Neighborhood.Exercise619.NExpr_rooted : NExpr.RootedConst := by sorry
