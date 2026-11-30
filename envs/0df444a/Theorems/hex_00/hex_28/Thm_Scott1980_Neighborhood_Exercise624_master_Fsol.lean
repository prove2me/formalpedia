-- Prove2me | Theorems.hex_00.hex_28.Thm_Scott1980_Neighborhood_Exercise624_master_Fsol
-- name    : Scott1980.Neighborhood.Exercise624.master_Fsol
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:24:13.686283+00:00
-- url     : https://prove2.me/theorems/00283948-f42d-52c7-a374-b3771b03f916
-- title:
--   Exercise624: master Fsol
-- statement:
--   The master (token set) of `D + (D×E)` is `fTok Γ_D Γ_E` — definitionally, the sum/product
--   masters expand to the tagged-union shape `gTok`/`fTok`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise624.lean#L206-L206
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise624.lean#L206-L206

import Definitions.hex_83.hex_a3.Def_Scott1980_Neighborhood_Exercise619PartB
import Definitions.hex_f6.hex_81.Def_Scott1980_Neighborhood_Exercise624
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise624

theorem Scott1980.Neighborhood.Exercise624.master_Fsol : (Fsol Dsol Esol).sys.master = fTok GammaD GammaE := by sorry
