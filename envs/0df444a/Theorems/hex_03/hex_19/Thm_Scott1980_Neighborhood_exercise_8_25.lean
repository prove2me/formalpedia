-- Prove2me | Theorems.hex_03.hex_19.Thm_Scott1980_Neighborhood_exercise_8_25
-- name    : Scott1980.Neighborhood.exercise_8_25
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:16:05.635037+00:00
-- url     : https://prove2.me/theorems/0319d6b9-beaf-5b66-ae0e-ef8258a4e0f3
-- title:
--   Neighborhood: exercise 8 25
-- statement:
--   **Exercise 8.25 (Scott 1981, PRG-19), the answer.** The concrete domain
--   `D := fixedNbhd (fixOp (tOpMap cCombinator))` (built in `Exercise825FixedPoint.lean` by the
--   fixed-point method of Exercise 8.23, applied to `T(a) := a → 𝒰^∞`) satisfies `D ≅ D → D`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise825.lean#L95-L99
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise825.lean#L95-L99

import Definitions.hex_db.hex_27.Def_Scott1980_Neighborhood_Exercise825Unit
import Definitions.hex_8f.hex_25.Def_Scott1980_Neighborhood_Exercise825FixedPoint
import Definitions.hex_85.hex_72.Def_Scott1980_Neighborhood_Exercise825
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood

theorem Scott1980.Neighborhood.exercise_8_25 :
    fixedNbhd (Exercise823.fixOp (tOpMap cCombinator)) ≅ᴰ
      funSpace (fixedNbhd (Exercise823.fixOp (tOpMap cCombinator)))
        (fixedNbhd (Exercise823.fixOp (tOpMap cCombinator))) := by sorry
