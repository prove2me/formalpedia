-- Prove2me | Theorems.hex_0d.hex_d6.Thm_Scott1980_Neighborhood_phi_inter
-- name    : Scott1980.Neighborhood.phi_inter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:51:44.28744+00:00
-- url     : https://prove2.me/theorems/0dd6d2ba-b021-5e80-bf5b-34c32f335878
-- title:
--   Neighborhood: phi inter
-- statement:
--   **Exercise 2.14 — `φ` preserves consistent intersections.** If `X, X'` are consistent
--   (`X ∩ X' ∈ 𝒟₀`), then `φ(X ∩ X') = φ(X) ∩ φ(X')`.
--
--   `↑(X ∩ X')` is the join of `↑X, ↑X'` in `|𝒟₀|` (the order is inclusion-reversed). `e`/`e.symm`
--   preserve this least upper bound, and the join of the consistent principals `↑φ(X), ↑φ(X')` is
--   `↑(φ(X) ∩ φ(X'))`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise214.lean#L78-L121
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise214.lean#L78-L121

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Definitions.hex_e3.hex_93.Def_Scott1980_Neighborhood_Exercise214
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.phi_inter (e : V₀.Element ≃o V₁.Element) {X X' : Set α}
    (hX : V₀.mem X) (hX' : V₀.mem X') (hXX' : V₀.mem (X ∩ X')) :
    phi e hXX' = phi e hX ∩ phi e hX' := by sorry
