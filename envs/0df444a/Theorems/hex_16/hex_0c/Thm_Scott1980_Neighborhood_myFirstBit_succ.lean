-- Prove2me | Theorems.hex_16.hex_0c.Thm_Scott1980_Neighborhood_myFirstBit_succ
-- name    : Scott1980.Neighborhood.myFirstBit_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:29:39.193055+00:00
-- url     : https://prove2.me/theorems/160c35b8-7d27-559e-a6eb-82a636ac1db0
-- title:
--   Neighborhood: my First Bit succ
-- statement:
--   **Unfolding equation** for `myFirstBit` at a successor argument, stated so `rw` fires cleanly
--   on the outer application (mirrors `LevelSetPrimrec.lean`'s `myUpsampleJointStep_eq`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitV.lean#L72-L75
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitV.lean#L72-L75

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_c6.hex_38.Def_Scott1980_Neighborhood_MinLevel
import Definitions.hex_68.hex_73.Def_Scott1980_Neighborhood_SplitV
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.myFirstBit_succ (m i : ℕ) :
    myFirstBit m (i + 1) =
      selectFn (isZero (i - myFirstBit m i)) (selectFn (myTestBit m i) i (i + 1))
        (myFirstBit m i) := by sorry
