-- Prove2me | Theorems.hex_01.hex_cd.Thm_Scott1980_Neighborhood_NeighborhoodSystem_PDmem_iff_fin
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.PDmem_iff_fin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:34:30.404532+00:00
-- url     : https://prove2.me/theorems/01cdd25c-a59a-4c4d-ad92-8f46a37240de
-- title:
--   Neighborhood System: PDmem iff fin
-- statement:
--   **Definition 7.9 — Scott's `⋃_{i<n}` form.** The neighbourhood family of `ℙ𝒟`, written with
--   a finite sequence `X : Fin n → 𝒟` exactly as Scott displays it: `W = ⋃_{i<n} ↓Xᵢ` with each
--   `Xᵢ ∈ 𝒟`. Equivalent to the `List` form via `List.ofFn` / `List.get`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition79.lean#L134-L160
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition79.lean#L134-L160

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Definitions.hex_12.hex_e6.Def_Scott1980_Neighborhood_Exercise120
import Mathlib.Tactic
import Definitions.hex_b1.hex_7a.Def_Scott1980_Neighborhood_Definition79
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.NeighborhoodSystem.PDmem_iff_fin {W : Set (Set α)} :
    V.PDmem W ↔ ∃ (n : ℕ) (X : Fin n → Set α),
      (∀ i, V.mem (X i)) ∧ W = ⋃ i, V.upSet (X i) := by sorry
