-- Prove2me | solution 2 for Scott1980.Neighborhood.Exercise722.repeatWord_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:51:14.527591+00:00
-- url     : https://prove2.me/submissions/e3ae4530-e70f-4146-9bbe-c20b6f952401

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Mathlib.Data.Set.Insert
import Definitions.hex_b3.hex_ca.Def_Scott1980_Neighborhood_Exercise722

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open NeighborhoodSystem ApproximableMap
namespace Scott1980.Neighborhood.Exercise722
theorem _root_.solution (w : List Bool) (n : ℕ) :
    repeatWord w (n + 1) = w ++ repeatWord w n := rfl
end Scott1980.Neighborhood.Exercise722
