-- Prove2me | Theorems.hex_31.hex_ed.Thm_Scott1980_Neighborhood_myFirstBit_testBit
-- name    : Scott1980.Neighborhood.myFirstBit_testBit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:32:13.683216+00:00
-- url     : https://prove2.me/theorems/31edb01d-9585-58a8-a082-39462832cd39
-- title:
--   Neighborhood: my First Bit test Bit
-- statement:
--   **`myFirstBit m N` is genuinely a set bit of `m`, whenever a witness exists below `N`.**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitV.lean#L128-L133
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitV.lean#L128-L133

import Definitions.hex_c4.hex_58.Def_Scott1980_Neighborhood_LevelSetPrimrec
import Definitions.hex_c6.hex_38.Def_Scott1980_Neighborhood_MinLevel
import Definitions.hex_68.hex_73.Def_Scott1980_Neighborhood_SplitV
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem Scott1980.Neighborhood.myFirstBit_testBit {m N : ℕ} (h : ∃ ℓ < N, m.testBit ℓ = true) :
    m.testBit (myFirstBit m N) = true := by sorry
