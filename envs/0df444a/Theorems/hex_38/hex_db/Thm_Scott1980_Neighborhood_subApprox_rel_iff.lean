-- Prove2me | Theorems.hex_38.hex_db.Thm_Scott1980_Neighborhood_subApprox_rel_iff
-- name    : Scott1980.Neighborhood.subApprox_rel_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:17:46.246922+00:00
-- url     : https://prove2.me/theorems/38db2081-7ff6-58e9-97d6-20959d778ad3
-- title:
--   Neighborhood: sub Approx rel iff
-- statement:
--   **`subApprox`'s relation, unfolded via `ofMono`/`ofContinuous`/`toFilter`.** `F subApprox G`
--   holds iff `G` is a genuine function-space neighbourhood containing `sub` of `F`'s least map (any
--   witnessing proof `hF` of `F`'s membership works, by proof irrelevance).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem86c.lean#L58-L61
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem86c.lean#L58-L61

import Definitions.hex_30.hex_7d.Def_Scott1980_Neighborhood_Theorem86
import Definitions.hex_fe.hex_e8.Def_Scott1980_Neighborhood_Theorem76
import Definitions.hex_af.hex_2e.Def_Scott1980_Neighborhood_Theorem86c
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap Sub8_6
variable {α : Type*} {E : NeighborhoodSystem α}

theorem Scott1980.Neighborhood.subApprox_rel_iff {F G : Set (ApproximableMap E E)} (hF : (funSpace E E).mem F) :
    (subApprox (E := E)).rel F G ↔
      (funSpace E E).mem G ∧ sub (toApproxMap ((funSpace E E).principal hF)) ∈ G := by sorry
