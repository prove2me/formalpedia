-- Prove2me | Theorems.hex_31.hex_8c.Thm_Scott1980_Neighborhood_ExampleB_prepend_append
-- name    : Scott1980.Neighborhood.ExampleB.prepend_append
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:05:26.707668+00:00
-- url     : https://prove2.me/theorems/318c3f92-207b-566a-bdb9-fd332d5aaca3
-- title:
--   Example B: prepend append
-- statement:
--   **Prepending is associative.** `σ(τX) = (στ)X`: prepending `σ` after `τ` is the same as
--   prepending the concatenation `σ ++ τ` in one step (used to compose `sigmaElt`, `Exercise216`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/ExampleB.lean#L157-L165
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/ExampleB.lean#L157-L165

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Data.List.Infix
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood NeighborhoodSystem

theorem Scott1980.Neighborhood.ExampleB.prepend_append (σ τ : Str) (X : Set Str) :
    prepend σ (prepend τ X) = prepend (σ ++ τ) X := by sorry
