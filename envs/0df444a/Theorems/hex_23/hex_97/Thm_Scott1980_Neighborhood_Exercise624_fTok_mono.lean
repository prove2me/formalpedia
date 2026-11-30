-- Prove2me | Theorems.hex_23.hex_97.Thm_Scott1980_Neighborhood_Exercise624_fTok_mono
-- name    : Scott1980.Neighborhood.Exercise624.fTok_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:23:45.042126+00:00
-- url     : https://prove2.me/theorems/23975dec-7421-53b7-bc01-413c1b8f0052
-- title:
--   Exercise624: f Tok mono
-- statement:
--   `fTok` is monotone in both arguments.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise624.lean#L92-L93
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise624.lean#L92-L93

import Definitions.hex_83.hex_a3.Def_Scott1980_Neighborhood_Exercise619PartB
import Definitions.hex_f6.hex_81.Def_Scott1980_Neighborhood_Exercise624
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise624

theorem Scott1980.Neighborhood.Exercise624.fTok_mono {p p' q q' : Set Str} (hp : p ⊆ p') (hq : q ⊆ q') : fTok p q ⊆ fTok p' q' := by sorry
