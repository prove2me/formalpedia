-- Prove2me | Theorems.hex_21.hex_24.Thm_Scott1980_Neighborhood_PeanoModel_graph_zero_right
-- name    : Scott1980.Neighborhood.PeanoModel.graph_zero_right
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:20:39.453632+00:00
-- url     : https://prove2.me/theorems/21246f47-ebdf-4998-88af-da021f71e373
-- title:
--   Peano Model: graph zero right
-- statement:
--   **Inversion at `0` (uses 4.5(i)).** Anything related to `0` on the left is `□` on the right:
--   `0 r k ⟹ k = □`. (The other generating rule would force `0 = n⁺`, impossible by 4.5(i).)
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem46.lean#L91-L96
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem46.lean#L91-L96

import Mathlib.Tactic
import Definitions.hex_27.hex_5f.Def_Scott1980_Neighborhood_Theorem46
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
universe u v
open Scott1980.Neighborhood.PeanoModel
variable {M : Type u} {N : Type v}

theorem Scott1980.Neighborhood.PeanoModel.graph_zero_right (P : PeanoModel M) (Q : PeanoModel N) {k : N}
    (h : Graph P Q P.zero k) : k = Q.zero := by sorry
