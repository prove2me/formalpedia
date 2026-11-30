-- Prove2me | Theorems.hex_0d.hex_00.Thm_Scott1980_Neighborhood_eq_iSupDirected_principal
-- name    : Scott1980.Neighborhood.eq_iSupDirected_principal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:22:56.556237+00:00
-- url     : https://prove2.me/theorems/0d0079b8-f1ec-51cb-82fb-7a8d8c26777f
-- title:
--   Neighborhood: eq i Sup Directed principal
-- statement:
--   **Algebraicity.** Every element `x` is the directed union of its own principal
--   ("finite"/compact) approximants: `x = ⋃ {↑X ∣ X ∈ x}`, now literally as an `iSupDirected`
--   (rather than `eq_iUnion_principal`'s membership-only form).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem85.lean#L120-L130
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem85.lean#L120-L130

import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u
variable {α : Type u} {E : NeighborhoodSystem α}
variable {γ : Type u} {V : NeighborhoodSystem γ}

theorem Scott1980.Neighborhood.eq_iSupDirected_principal (x : V.Element) :
    x = iSupDirected (fun i : {X : Set γ // x.mem X} => V.principal (x.sub i.2))
      (principalFamily_directed x) := by sorry
