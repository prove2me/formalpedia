-- Prove2me | Theorems.hex_27.hex_4f.Thm_Scott1980_Neighborhood_ComputableBisection_negIdxFromBisection_congr
-- name    : Scott1980.Neighborhood.ComputableBisection.negIdxFromBisection_congr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:17:56.97329+00:00
-- url     : https://prove2.me/theorems/274f7377-64c3-5482-ac00-edeafe3ec114
-- title:
--   Computable Bisection: neg Idx From Bisection congr
-- statement:
--   **`negIdxFromBisection` is a well-defined function of sets**, the same argument as
--   `posIdxFromBisection_congr` with `B.right_congr` in place of `B.left_congr`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812e.lean#L160-L176
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812e.lean#L160-L176

import Definitions.hex_0f.hex_17.Def_Scott1980_Neighborhood_Exercise812d
import Definitions.hex_de.hex_d3.Def_Scott1980_Neighborhood_Exercise812e
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive
open Scott1980.Neighborhood.ComputableBisection
variable {α γ : Type*} {V : NeighborhoodSystem α} {W : NeighborhoodSystem γ}
  (P : ComputablePresentation V) (hDiff : IsComputableDiff P)
  {Q : ComputablePresentation W} (B : ComputableBisection Q) (hWnomin : W.NoMinimal)
variable {n n' k k' m m' : ℕ}

theorem Scott1980.Neighborhood.ComputableBisection.negIdxFromBisection_congr (hpos : V.IsPositive) (hnomin : V.NoMinimal)
    (hdiffClosed : V.DiffClosed) (hn : P.X n = P.X n') (hk : P.X k = P.X k')
    (hm : Q.X m = Q.X m') :
    Q.X (negIdxFromBisection P hDiff B n m k) = Q.X (negIdxFromBisection P hDiff B n' m' k') := by sorry
