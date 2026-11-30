-- Prove2me | Theorems.hex_22.hex_fa.Thm_Scott1980_Neighborhood_Exercise619_prodTokNbhd_master_eq
-- name    : Scott1980.Neighborhood.Exercise619.prodTokNbhd_master_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:13:30.64193+00:00
-- url     : https://prove2.me/theorems/22fab049-9746-5e9a-82d9-a2b038b58cb3
-- title:
--   Exercise619: prod Tok Nbhd master eq
-- statement:
--   `prodTokNbhd D₀.master D₁.master` is exactly the sum master `{Λ} ∪ 0Δ₀ ∪ 1Δ₁`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise619.lean#L429-L429
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise619.lean#L429-L429

import Definitions.hex_ea.hex_3f.Def_Scott1980_Neighborhood_Example62
import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_fb.hex_cf.Def_Scott1980_Neighborhood_Exercise619
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Example62 ExampleB
open Scott1980.Neighborhood.Exercise619
variable {D₀ D₁ : NeighborhoodSystem Str}
variable {h₀ : ∀ X, D₀.mem X → X.Nonempty} {h₁ : ∀ Y, D₁.mem Y → Y.Nonempty}

theorem Scott1980.Neighborhood.Exercise619.prodTokNbhd_master_eq : prodTokNbhd D₀.master D₁.master = sumTokMaster D₀ D₁ := by sorry
