-- Prove2me | Theorems.hex_44.hex_29.Thm_Scott1980_Neighborhood_Example62Regular_select_nil
-- name    : Scott1980.Neighborhood.Example62Regular.select_nil
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:11:25.517568+00:00
-- url     : https://prove2.me/theorems/44298e1f-de7b-5669-8a45-ffa3fcd44131
-- title:
--   Example62 Regular: select nil
-- statement:
--   **Scott's selector recursion, base case `aΛ = a`.**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example62Regular.lean#L67-L68
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example62Regular.lean#L67-L68

import Mathlib.Computability.MyhillNerode
import Definitions.hex_d1.hex_93.Def_Scott1980_Neighborhood_Example62Regular
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Example62Regular
open Language
variable {n : ℕ}

theorem Scott1980.Neighborhood.Example62Regular.select_nil (a : Tree n) : select a [] = a := by sorry
