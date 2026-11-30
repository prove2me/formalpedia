-- Prove2me | Theorems.hex_21.hex_0c.Thm_Scott1980_Neighborhood_Exercise421_addIso_zero
-- name    : Scott1980.Neighborhood.Exercise421.addIso_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:33:34.69361+00:00
-- url     : https://prove2.me/theorems/210c1342-1e25-43f2-866d-e3bda5f81226
-- title:
--   Exercise421: add Iso zero
-- statement:
--   The isomorphism sends `0` to the distinguished element `m` of `[m]`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise421.lean#L157-L157
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise421.lean#L157-L157

import Definitions.hex_04.hex_db.Def_Scott1980_Neighborhood_Exercise414
import Mathlib.Tactic
import Definitions.hex_08.hex_76.Def_Scott1980_Neighborhood_Exercise421
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise421
open Scott1980.Neighborhood.Exercise414

theorem Scott1980.Neighborhood.Exercise421.addIso_zero (m : ℕ) : (addIso m 0 : ℕ) = m := by sorry
