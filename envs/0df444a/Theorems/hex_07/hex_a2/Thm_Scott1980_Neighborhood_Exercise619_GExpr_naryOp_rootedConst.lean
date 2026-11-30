-- Prove2me | Theorems.hex_07.hex_a2.Thm_Scott1980_Neighborhood_Exercise619_GExpr_naryOp_rootedConst
-- name    : Scott1980.Neighborhood.Exercise619.GExpr.naryOp_rootedConst
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:16:31.853727+00:00
-- url     : https://prove2.me/theorems/07a28fdc-91e8-54f4-8ff0-8b9f7bfa578e
-- title:
--   GExpr: nary Op rooted Const
-- statement:
--   The `Λ ∈ tok` side-condition is preserved by any n-ary fold whose binary operation preserves it
--   (all four of `+`, `×`, `⊕`, `⊗` do, definitionally).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise621.lean#L980-L988
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise621.lean#L980-L988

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

theorem Scott1980.Neighborhood.Exercise619.GExpr.naryOp_rootedConst {op : GExpr → GExpr → GExpr}
    (hop : ∀ x y, (op x y).RootedConst ↔ x.RootedConst ∧ y.RootedConst) :
    ∀ (a : GExpr) (l : List GExpr), a.RootedConst → (∀ b ∈ l, b.RootedConst) →
      (GExpr.naryOp op a l).RootedConst
  := by sorry
