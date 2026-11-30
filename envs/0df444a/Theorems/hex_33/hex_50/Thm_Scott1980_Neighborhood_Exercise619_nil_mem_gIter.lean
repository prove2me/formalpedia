-- Prove2me | Theorems.hex_33.hex_50.Thm_Scott1980_Neighborhood_Exercise619_nil_mem_gIter
-- name    : Scott1980.Neighborhood.Exercise619.nil_mem_gIter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:24:41.212661+00:00
-- url     : https://prove2.me/theorems/3350a741-a23a-4e48-936c-7bcc48f359ca
-- title:
--   Exercise619: nil mem g Iter
-- statement:
--   The Exercise619 construction uses the nil mem g Iter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise621.lean#L879-L881
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise621.lean#L879-L881

import Definitions.hex_83.hex_a3.Def_Scott1980_Neighborhood_Exercise619PartB
import Definitions.hex_fd.hex_e3.Def_Scott1980_Neighborhood_Exercise621
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise510
open Scott1980.Neighborhood.Exercise619
variable {D₀ D₁ : NeighborhoodSystem Str}
variable {h₀ : ∀ X, D₀.mem X → X.Nonempty} {h₁ : ∀ Y, D₁.mem Y → Y.Nonempty}
variable {A₀ A₁ B₀ B₁ : ScottSys}
variable {C₀ C₁ : ScottSys}

theorem Scott1980.Neighborhood.Exercise619.nil_mem_gIter (T : GExpr) (hT : T.RootedConst) : ∀ n, ([] : Str) ∈ gIter T n
  := by sorry
