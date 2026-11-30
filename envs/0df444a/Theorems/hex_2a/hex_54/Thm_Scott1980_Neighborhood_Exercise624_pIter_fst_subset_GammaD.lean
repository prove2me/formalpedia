-- Prove2me | Theorems.hex_2a.hex_54.Thm_Scott1980_Neighborhood_Exercise624_pIter_fst_subset_GammaD
-- name    : Scott1980.Neighborhood.Exercise624.pIter_fst_subset_GammaD
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:18:39.556479+00:00
-- url     : https://prove2.me/theorems/2a54064d-b40c-5ab3-8819-e2f03edb36cb
-- title:
--   Exercise624: p Iter fst subset Gamma D
-- statement:
--   Each stage sits inside the colimit `Γ_D` (choice-free; avoids `Set.subset_iUnion`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise624.lean#L142-L143
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise624.lean#L142-L143

import Definitions.hex_83.hex_a3.Def_Scott1980_Neighborhood_Exercise619PartB
import Definitions.hex_f6.hex_81.Def_Scott1980_Neighborhood_Exercise624
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise624

theorem Scott1980.Neighborhood.Exercise624.pIter_fst_subset_GammaD (m : ℕ) : (pIter m).1 ⊆ GammaD := by sorry
