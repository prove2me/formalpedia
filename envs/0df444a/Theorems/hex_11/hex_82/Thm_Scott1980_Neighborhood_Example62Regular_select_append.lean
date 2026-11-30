-- Prove2me | Theorems.hex_11.hex_82.Thm_Scott1980_Neighborhood_Example62Regular_select_append
-- name    : Scott1980.Neighborhood.Example62Regular.select_append
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:00:12.973494+00:00
-- url     : https://prove2.me/theorems/11821348-8e69-51a3-a6d3-50adcbb1ca90
-- title:
--   Example62 Regular: select append
-- statement:
--   Composing selectors: `a(στ) = (aσ)τ`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example62Regular.lean#L81-L83
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example62Regular.lean#L81-L83

import Mathlib.Computability.MyhillNerode
import Definitions.hex_d1.hex_93.Def_Scott1980_Neighborhood_Example62Regular
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Example62Regular
open Language
variable {n : ℕ}

theorem Scott1980.Neighborhood.Example62Regular.select_append (a : Tree n) (σ τ : List (Fin n)) :
    select a (σ ++ τ) = select (select a σ) τ := by sorry
