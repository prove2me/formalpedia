-- Prove2me | Theorems.hex_1b.hex_c5.Thm_Scott1980_Neighborhood_Exercise624_gTok_mono
-- name    : Scott1980.Neighborhood.Exercise624.gTok_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:18:38.338748+00:00
-- url     : https://prove2.me/theorems/1bc55eee-df43-5c3f-b0b1-2d3a31b92128
-- title:
--   Exercise624: g Tok mono
-- statement:
--   `gTok` is monotone in both arguments.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise624.lean#L85-L89
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise624.lean#L85-L89

import Definitions.hex_83.hex_a3.Def_Scott1980_Neighborhood_Exercise619PartB
import Definitions.hex_f6.hex_81.Def_Scott1980_Neighborhood_Exercise624
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise624

theorem Scott1980.Neighborhood.Exercise624.gTok_mono {p p' q q' : Set Str} (hp : p ⊆ p') (hq : q ⊆ q') : gTok p q ⊆ gTok p' q' := by sorry
