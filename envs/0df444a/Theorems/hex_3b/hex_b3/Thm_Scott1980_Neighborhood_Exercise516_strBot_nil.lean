-- Prove2me | Theorems.hex_3b.hex_b3.Thm_Scott1980_Neighborhood_Exercise516_strBot_nil
-- name    : Scott1980.Neighborhood.Exercise516.strBot_nil
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:14:28.205526+00:00
-- url     : https://prove2.me/theorems/3bb362b7-0c60-5615-b9f5-f96ad53ef729
-- title:
--   Exercise516: str Bot nil
-- statement:
--   `⊥ = []⊥` in `C` (the cone of `Λ` is the master).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516ThueMorse.lean#L127-L132
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516ThueMorse.lean#L127-L132

import Definitions.hex_7e.hex_00.Def_Scott1980_Neighborhood_Exercise516
import Mathlib.Data.Nat.Bits
import Definitions.hex_43.hex_d1.Def_Scott1980_Neighborhood_Exercise516ThueMorse
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44 Exercise419

theorem Scott1980.Neighborhood.Exercise516.strBot_nil : strBot [] = C.bot := by sorry
