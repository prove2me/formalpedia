-- Prove2me | Theorems.hex_2e.hex_1e.Thm_Scott1980_Neighborhood_Exercise722_Ssys_interEq_computable
-- name    : Scott1980.Neighborhood.Exercise722.Ssys_interEq_computable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:27:15.459694+00:00
-- url     : https://prove2.me/theorems/2e1eaa8d-b729-5749-b334-d938288bbd4f
-- title:
--   Exercise722: Ssys inter Eq computable
-- statement:
--   **Exercise 7.22k.** Definition 7.1 relation (i) is recursively decidable for `Ssys`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Presentation.lean#L940-L946
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Presentation.lean#L940-L946

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_0c.hex_5b.Def_Scott1980_Neighborhood_Exercise722Decide
import Definitions.hex_03.hex_fd.Def_Scott1980_Neighborhood_Exercise722Presentation
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open Set Domain.Recursive
set_option maxHeartbeats 5000000

theorem Scott1980.Neighborhood.Exercise722.Ssys_interEq_computable :
    RecDecidable₃ (fun n m k => SsysX n ∩ SsysX m = SsysX k) := by sorry
