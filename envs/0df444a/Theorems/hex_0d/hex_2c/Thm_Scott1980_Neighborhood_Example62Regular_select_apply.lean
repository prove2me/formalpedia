-- Prove2me | Theorems.hex_0d.hex_2c.Thm_Scott1980_Neighborhood_Example62Regular_select_apply
-- name    : Scott1980.Neighborhood.Example62Regular.select_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:04:36.392654+00:00
-- url     : https://prove2.me/theorems/0d2cb379-1f39-57d8-bf4d-2c4a1a893318
-- title:
--   Example62 Regular: select apply
-- statement:
--   The Example62 Regular construction uses the select apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example62Regular.lean#L61-L61
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example62Regular.lean#L61-L61

import Mathlib.Computability.MyhillNerode
import Definitions.hex_d1.hex_93.Def_Scott1980_Neighborhood_Example62Regular
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Example62Regular
open Language
variable {n : ℕ}

theorem Scott1980.Neighborhood.Example62Regular.select_apply (a : Tree n) (σ τ : List (Fin n)) : select a σ τ = a (σ ++ τ) := by sorry

attribute [defeq] Scott1980.Neighborhood.Example62Regular.select_apply
