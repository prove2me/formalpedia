-- Prove2me | Theorems.hex_0c.hex_b3.Thm_Scott1980_Neighborhood_Exercise624_Dsol_subsystem
-- name    : Scott1980.Neighborhood.Exercise624.Dsol_subsystem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:24:43.63614+00:00
-- url     : https://prove2.me/theorems/0cb38f43-0c4b-525e-9748-13f49b599b20
-- title:
--   Exercise624: Dsol subsystem
-- statement:
--   **`{Γ_D} ◁ D + (D × E)`.** The singleton system `D = {Γ_D}` is a subsystem of `D + (D×E)`: by the
--   fixed point its only neighbourhood `Γ_D` is the master of `D + (D×E)`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise624.lean#L213-L222
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise624.lean#L213-L222

import Definitions.hex_83.hex_a3.Def_Scott1980_Neighborhood_Exercise619PartB
import Definitions.hex_f6.hex_81.Def_Scott1980_Neighborhood_Exercise624
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise624

theorem Scott1980.Neighborhood.Exercise624.Dsol_subsystem : Dsol.sys ◁ (Fsol Dsol Esol).sys := by sorry
