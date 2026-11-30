-- Prove2me | Theorems.hex_01.hex_ae.Thm_Scott1980_Neighborhood_Exercise624_master_Gsol
-- name    : Scott1980.Neighborhood.Exercise624.master_Gsol
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:24:36.824218+00:00
-- url     : https://prove2.me/theorems/01ae88da-62f6-5972-b308-d4410ab6fff2
-- title:
--   Exercise624: master Gsol
-- statement:
--   The master (token set) of `D + E` is `gTok Γ_D Γ_E`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise624.lean#L209-L209
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise624.lean#L209-L209

import Definitions.hex_83.hex_a3.Def_Scott1980_Neighborhood_Exercise619PartB
import Definitions.hex_f6.hex_81.Def_Scott1980_Neighborhood_Exercise624
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise624

theorem Scott1980.Neighborhood.Exercise624.master_Gsol : (Gsol Dsol Esol).sys.master = gTok GammaD GammaE := by sorry
