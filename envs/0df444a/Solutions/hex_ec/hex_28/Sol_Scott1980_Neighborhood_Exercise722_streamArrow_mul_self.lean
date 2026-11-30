-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise722.streamArrow_mul_self
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:37:49.662242+00:00
-- url     : https://prove2.me/submissions/7aa2c19f-0191-462f-8ce7-5ad852b80f45

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Mathlib.Data.Set.Insert
import Definitions.hex_b3.hex_ca.Def_Scott1980_Neighborhood_Exercise722
import Theorems.hex_a3.hex_c8.Thm_Scott1980_Neighborhood_Exercise722_streamArrow_le_mul_self
import Theorems.hex_a1.hex_a3.Thm_Scott1980_Neighborhood_Exercise722_streamArrow_mul_self_le

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open NeighborhoodSystem ApproximableMap
namespace Scott1980.Neighborhood.Exercise722
theorem _root_.solution (σ : List Bool) :
    mulElem (streamArrow σ) (streamArrow σ) = streamArrow σ :=
  le_antisymm (streamArrow_mul_self_le σ) (streamArrow_le_mul_self σ)
end Scott1980.Neighborhood.Exercise722
