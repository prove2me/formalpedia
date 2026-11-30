-- Prove2me | Theorems.hex_23.hex_c5.Thm_Scott1980_Neighborhood_Exercise516_tm_two_mul
-- name    : Scott1980.Neighborhood.Exercise516.tm_two_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:35:06.517224+00:00
-- url     : https://prove2.me/theorems/23c5cfd5-40fd-5119-bfca-91a2715c9088
-- title:
--   Exercise516: tm two mul
-- statement:
--   The even recurrence `tm (2n) = tm n` (appending a `0`-digit does not change the parity).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516ThueMorse.lean#L156-L159
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516ThueMorse.lean#L156-L159

import Definitions.hex_7e.hex_00.Def_Scott1980_Neighborhood_Exercise516
import Mathlib.Data.Nat.Bits
import Definitions.hex_43.hex_d1.Def_Scott1980_Neighborhood_Exercise516ThueMorse
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44 Exercise419

theorem Scott1980.Neighborhood.Exercise516.tm_two_mul (n : ℕ) : tm (2 * n) = tm n := by sorry
