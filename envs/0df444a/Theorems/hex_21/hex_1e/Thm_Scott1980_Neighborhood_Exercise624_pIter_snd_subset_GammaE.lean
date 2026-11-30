-- Prove2me | Theorems.hex_21.hex_1e.Thm_Scott1980_Neighborhood_Exercise624_pIter_snd_subset_GammaE
-- name    : Scott1980.Neighborhood.Exercise624.pIter_snd_subset_GammaE
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:18:41.62407+00:00
-- url     : https://prove2.me/theorems/211eecfc-cea7-5a82-baeb-e8136e56443c
-- title:
--   Exercise624: p Iter snd subset Gamma E
-- statement:
--   Each stage sits inside the colimit `Γ_E` (choice-free).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise624.lean#L146-L147
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise624.lean#L146-L147

import Definitions.hex_83.hex_a3.Def_Scott1980_Neighborhood_Exercise619PartB
import Definitions.hex_f6.hex_81.Def_Scott1980_Neighborhood_Exercise624
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise624

theorem Scott1980.Neighborhood.Exercise624.pIter_snd_subset_GammaE (m : ℕ) : (pIter m).2 ⊆ GammaE := by sorry
