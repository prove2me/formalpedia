-- Prove2me | Theorems.hex_45.hex_30.Thm_Scott1980_Neighborhood_unionMap_rel_Ypd_iff
-- name    : Scott1980.Neighborhood.unionMap_rel_Ypd_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:44:11.36648+00:00
-- url     : https://prove2.me/theorems/4530116d-e4ff-56c4-9ae5-59f17bacf125
-- title:
--   Neighborhood: union Map rel Ypd iff
-- statement:
--   **Exercise 7.20 — the relation of `union` at the level of `ℙℙ𝒟`/`ℙ𝒟`-codes.** For any
--   presentation `Q` of `ℙ𝒟` whose `c`-th neighbourhood is `Y_c = ⋃_{a∈dl c} ↓Xₐ` (e.g. the
--   `PDPresentation` of Proposition 7.10), and the canonical enumeration `(ℙℙ𝒟).Ypd Q` of `ℙℙ𝒟`,
--   `(union).rel ((ℙℙ𝒟).Ypd Q n) (ℙ𝒟.Ypd P m) ↔ ∀ c ∈ dl n, ∀ a ∈ dl c, ∃ b ∈ dl m, Xₐ ⊆ X_b`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise720.lean#L163-L184
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise720.lean#L163-L184

import Definitions.hex_d8.hex_05.Def_Scott1980_Neighborhood_Proposition710
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_8e.hex_2f.Def_Scott1980_Neighborhood_Exercise719
import Definitions.hex_f9.hex_cf.Def_Scott1980_Neighborhood_Exercise720
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*}

theorem Scott1980.Neighborhood.unionMap_rel_Ypd_iff {V : NeighborhoodSystem α} (P : ComputablePresentation V)
    (Q : ComputablePresentation V.PowerDomain) (hQ : ∀ c, Q.X c = V.Ypd P c) {n m : ℕ} :
    (unionMap V).rel (V.PowerDomain.Ypd Q n) (V.Ypd P m)
      ↔ ∀ c ∈ decodeList n, ∀ a ∈ decodeList c, ∃ b ∈ decodeList m, P.X a ⊆ P.X b := by sorry
