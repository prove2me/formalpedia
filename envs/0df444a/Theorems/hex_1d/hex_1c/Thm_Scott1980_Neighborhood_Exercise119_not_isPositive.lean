-- Prove2me | Theorems.hex_1d.hex_1c.Thm_Scott1980_Neighborhood_Exercise119_not_isPositive
-- name    : Scott1980.Neighborhood.Exercise119.not_isPositive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:31:24.975464+00:00
-- url     : https://prove2.me/theorems/1d1ca0a3-3a33-562f-b513-0669edcb824a
-- title:
--   Exercise119: not is Positive
-- statement:
--   **Exercise 1.19 — the example is not positive.** `{0,1}` and `{1,2}` are neighbourhoods whose
--   intersection `{1}` is non-empty but is *not* a neighbourhood, contradicting (ii′).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise119.lean#L137-L141
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise119.lean#L137-L141

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_2a.hex_6e.Def_Scott1980_Neighborhood_Exercise119
set_option autoImplicit true
set_option linter.unusedSimpArgs false
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise119
open Scott1980.Neighborhood

theorem Scott1980.Neighborhood.Exercise119.not_isPositive : ¬ notPositiveSystem.IsPositive := by sorry
