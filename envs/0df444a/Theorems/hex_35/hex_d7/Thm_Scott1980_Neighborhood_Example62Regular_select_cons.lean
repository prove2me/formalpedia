-- Prove2me | Theorems.hex_35.hex_d7.Thm_Scott1980_Neighborhood_Example62Regular_select_cons
-- name    : Scott1980.Neighborhood.Example62Regular.select_cons
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:33:53.984485+00:00
-- url     : https://prove2.me/theorems/35d7f594-b859-5d72-a87e-9394b4004f4b
-- title:
--   Example62 Regular: select cons
-- statement:
--   **Scott's selector recursion, step `a(iσ) = (aᵢ)σ`.** Reading the digit `i` then `σ` is the same
--   as descending to the `i`-th child `aᵢ` and reading `σ` there.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example62Regular.lean#L72-L74
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example62Regular.lean#L72-L74

import Mathlib.Computability.MyhillNerode
import Definitions.hex_d1.hex_93.Def_Scott1980_Neighborhood_Example62Regular
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Example62Regular
open Language
variable {n : ℕ}

theorem Scott1980.Neighborhood.Example62Regular.select_cons (a : Tree n) (i : Fin n) (σ : List (Fin n)) :
    select a (i :: σ) = select (child a i) σ := by sorry
