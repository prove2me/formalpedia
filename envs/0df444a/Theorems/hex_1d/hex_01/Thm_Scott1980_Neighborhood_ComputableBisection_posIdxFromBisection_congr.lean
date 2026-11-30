-- Prove2me | Theorems.hex_1d.hex_01.Thm_Scott1980_Neighborhood_ComputableBisection_posIdxFromBisection_congr
-- name    : Scott1980.Neighborhood.ComputableBisection.posIdxFromBisection_congr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:17:56.899636+00:00
-- url     : https://prove2.me/theorems/1d01678a-4810-578a-a8ac-0f7a0c63e02f
-- title:
--   Computable Bisection: pos Idx From Bisection congr
-- statement:
--   **`posIdxFromBisection` is a well-defined function of sets**: its *output set*
--   `Q.X (posIdxFromBisection …)` depends only on `P.X n`, `Q.X m`, `P.X k` as sets, not on the raw
--   indices `n, m, k` chosen to present them. Four-way case split on the two `{0,1}`-valued deciders:
--   three of the four cases collapse to the shared fallback value `m`/`m'` (needing only `hm`); only the
--   "both deciders silent" case needs `B.left_congr`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812e.lean#L140-L156
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812e.lean#L140-L156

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

theorem Scott1980.Neighborhood.ComputableBisection.posIdxFromBisection_congr (hpos : V.IsPositive) (hnomin : V.NoMinimal)
    (hdiffClosed : V.DiffClosed) (hn : P.X n = P.X n') (hk : P.X k = P.X k')
    (hm : Q.X m = Q.X m') :
    Q.X (posIdxFromBisection P hDiff B n m k) = Q.X (posIdxFromBisection P hDiff B n' m' k') := by sorry
