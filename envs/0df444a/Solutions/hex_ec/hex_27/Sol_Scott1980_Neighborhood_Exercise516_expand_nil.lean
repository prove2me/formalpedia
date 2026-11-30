-- Prove2me | solution 1 for Scott1980.Neighborhood.Exercise516.expand_nil
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:27:46.104303+00:00
-- url     : https://prove2.me/submissions/bbad8d45-32cf-4bfd-826a-1eb97fa1209a

import Definitions.hex_7e.hex_00.Def_Scott1980_Neighborhood_Exercise516
import Mathlib.Data.Nat.Bits
import Definitions.hex_43.hex_d1.Def_Scott1980_Neighborhood_Exercise516ThueMorse

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44 Exercise419
namespace Scott1980.Neighborhood.Exercise516
theorem _root_.solution : expand [] = [] := rfl
end Scott1980.Neighborhood.Exercise516
