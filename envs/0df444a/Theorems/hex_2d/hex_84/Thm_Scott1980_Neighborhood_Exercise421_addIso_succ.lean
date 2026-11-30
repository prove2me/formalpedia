-- Prove2me | Theorems.hex_2d.hex_84.Thm_Scott1980_Neighborhood_Exercise421_addIso_succ
-- name    : Scott1980.Neighborhood.Exercise421.addIso_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:33:26.968472+00:00
-- url     : https://prove2.me/theorems/2d840bcd-200f-5f40-9afc-62ccead77346
-- title:
--   Exercise421: add Iso succ
-- statement:
--   The isomorphism preserves the successor: `addIso m (n⁺) = (addIso m n)⁺`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise421.lean#L160-L161
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise421.lean#L160-L161

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Mathlib.Tactic
import Definitions.hex_08.hex_76.Def_Scott1980_Neighborhood_Exercise421
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise421
open Scott1980.Neighborhood.Exercise414

theorem Scott1980.Neighborhood.Exercise421.addIso_succ (m n : ℕ) : (addIso m (n + 1) : ℕ) = (addIso m n : ℕ) + 1 := by sorry
