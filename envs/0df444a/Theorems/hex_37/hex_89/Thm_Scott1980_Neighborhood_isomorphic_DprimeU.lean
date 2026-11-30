-- Prove2me | Theorems.hex_37.hex_89.Thm_Scott1980_Neighborhood_isomorphic_DprimeU
-- name    : Scott1980.Neighborhood.isomorphic_DprimeU
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:12:54.877801+00:00
-- url     : https://prove2.me/theorems/37893c87-7dbd-5d6b-9e56-c08796b065f8
-- title:
--   Neighborhood: isomorphic Dprime U
-- statement:
--   **First sentence of Theorem 8.8 (isomorphism half).** `D ≅ᴰ D'`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88a.lean#L329-L329
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88a.lean#L329-L329

import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88
import Definitions.hex_7b.hex_48.Def_Scott1980_Neighborhood_Definition610
import Definitions.hex_9a.hex_3a.Def_Scott1980_Neighborhood_Lemma615
import Mathlib.Data.Countable.Defs
import Definitions.hex_9f.hex_6d.Def_Scott1980_Neighborhood_Theorem88a
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*}
variable (D : NeighborhoodSystem α) (e : ℕ → Set α)
  (hcover : ∀ S, D.mem S ↔ ∃ n, S = e n) (he0 : e 0 = D.master)

theorem Scott1980.Neighborhood.isomorphic_DprimeU : D ≅ᴰ DprimeU D e hcover he0 := by sorry
