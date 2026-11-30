-- Prove2me | Theorems.hex_21.hex_71.Thm_Scott1980_Neighborhood_FinalSegment_eq_topElement_of_isTotal
-- name    : Scott1980.Neighborhood.FinalSegment.eq_topElement_of_isTotal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:51:25.263348+00:00
-- url     : https://prove2.me/theorems/2171d483-d928-5b86-bae0-f019eb4c2d7c
-- title:
--   Final Segment: eq top Element of is Total
-- statement:
--   It is the *unique* total element: any total `x` equals `topElement`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise125.lean#L212-L214
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise125.lean#L212-L214

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Order.UpperLower.Basic
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic
import Definitions.hex_fc.hex_6d.Def_Scott1980_Neighborhood_Exercise125
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.FinalSegment
open NeighborhoodSystem
variable {Δ : Type*} [LinearOrder Δ] [Nonempty Δ]
variable [WellFoundedLT Δ]
omit [WellFoundedLT Δ]

theorem Scott1980.Neighborhood.FinalSegment.eq_topElement_of_isTotal {x : (finalSegmentSystem Δ).Element}
    (hx : (finalSegmentSystem Δ).IsTotal x) : x = topElement := by sorry
