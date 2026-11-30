-- Prove2me | Theorems.hex_05.hex_75.Thm_Scott1980_Neighborhood_Exercise619_sumTok_mem_master
-- name    : Scott1980.Neighborhood.Exercise619.sumTok_mem_master
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:12:40.874135+00:00
-- url     : https://prove2.me/theorems/0575080b-1f4a-5780-bfb5-39535f812db4
-- title:
--   Exercise619: sum Tok mem master
-- statement:
--   The Exercise619 construction uses the sum Tok mem master property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise619.lean#L138-L138
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise619.lean#L138-L138

import Definitions.hex_ea.hex_3f.Def_Scott1980_Neighborhood_Example62
import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_fb.hex_cf.Def_Scott1980_Neighborhood_Exercise619
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Example62 ExampleB
open Scott1980.Neighborhood.Exercise619
variable {D₀ D₁ : NeighborhoodSystem Str}
variable {h₀ : ∀ X, D₀.mem X → X.Nonempty} {h₁ : ∀ Y, D₁.mem Y → Y.Nonempty}

theorem Scott1980.Neighborhood.Exercise619.sumTok_mem_master : (sumTok D₀ D₁ h₀ h₁).mem (sumTokMaster D₀ D₁) := by sorry
