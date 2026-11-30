-- Prove2me | solution 1 for Scott1980.Neighborhood.isFinitaryProjection_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:08:11.833457+00:00
-- url     : https://prove2.me/submissions/20c219c5-e303-46cf-bfc1-8b340cb9cbcc

import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_d3.hex_d2.Def_Scott1980_Neighborhood_Exercise213
import Definitions.hex_fa.hex_3f.Def_Scott1980_Neighborhood_Proposition611
import Definitions.hex_30.hex_7d.Def_Scott1980_Neighborhood_Theorem86
import Theorems.hex_17.hex_d0.Thm_Scott1980_Neighborhood_sub_sub
import Theorems.hex_b8.hex_6c.Thm_Scott1980_Neighborhood_isFinitaryProjection_of_sub_eq_self

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u
variable {α : Type u} {E : NeighborhoodSystem α}
namespace Scott1980.Neighborhood
theorem _root_.solution (f : ApproximableMap E E) : IsFinitaryProjection (sub f) :=
  isFinitaryProjection_of_sub_eq_self (sub_sub f)
end Scott1980.Neighborhood
