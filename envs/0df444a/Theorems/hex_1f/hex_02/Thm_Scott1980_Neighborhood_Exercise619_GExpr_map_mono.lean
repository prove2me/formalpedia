-- Prove2me | Theorems.hex_1f.hex_02.Thm_Scott1980_Neighborhood_Exercise619_GExpr_map_mono
-- name    : Scott1980.Neighborhood.Exercise619.GExpr.map_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:21:37.486852+00:00
-- url     : https://prove2.me/theorems/1f02d97c-3dac-5c2e-bd24-1338ce154ec8
-- title:
--   GExpr: map mono
-- statement:
--   **`λf. T(f)` is monotone** (the order half of *continuous on maps*).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise621.lean#L659-L666
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise621.lean#L659-L666

import Definitions.hex_83.hex_a3.Def_Scott1980_Neighborhood_Exercise619PartB
import Definitions.hex_fd.hex_e3.Def_Scott1980_Neighborhood_Exercise621
import Theorems.hex_86.hex_bf.Thm_Scott1980_Neighborhood_Exercise619_FExpr_map_mono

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

theorem Scott1980.Neighborhood.Exercise619.GExpr.map_mono : (T : GExpr) → {X Y : ScottSys} → {f f' : ApproximableMap X.sys Y.sys} →
    f ≤ f' → T.map f ≤ T.map f'
  := by sorry
