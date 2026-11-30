-- Prove2me | Theorems.hex_21.hex_0a.Thm_Scott1980_Neighborhood_Exercise619_oplusTok_mem_embF_inv
-- name    : Scott1980.Neighborhood.Exercise619.oplusTok_mem_embF_inv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:17:59.29212+00:00
-- url     : https://prove2.me/theorems/210a7da1-c409-5c46-b13d-7dde19599719
-- title:
--   Exercise619: oplus Tok mem emb F inv
-- statement:
--   The Exercise619 construction uses the oplus Tok mem emb F inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise621.lean#L185-L190
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise621.lean#L185-L190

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

theorem Scott1980.Neighborhood.Exercise619.oplusTok_mem_embF_inv {W : Set Str} (h : (oplusTok D₀ D₁ h₀ h₁).mem (embBit false W)) :
    D₀.mem W := by sorry
