-- Prove2me | Theorems.hex_3b.hex_b8.Thm_Scott1980_Neighborhood_myFoldl_subset
-- name    : Scott1980.Neighborhood.myFoldl_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:14:12.654126+00:00
-- url     : https://prove2.me/theorems/3bb800c5-4a97-58f8-8c42-5ddc508500e8
-- title:
--   Neighborhood: my Foldl subset
-- statement:
--   **Folding only ever shrinks the presented set.**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88l.lean#L80-L89
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88l.lean#L80-L89

import Definitions.hex_ad.hex_77.Def_Scott1980_Neighborhood_Theorem88k
import Definitions.hex_24.hex_64.Def_Scott1980_Neighborhood_Theorem88l
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α} (P : ComputablePresentation V)
  (qChar cons : ℕ → ℕ)
variable {P qChar cons}

theorem Scott1980.Neighborhood.myFoldl_subset
    (hcons : ∀ n m, cons (Nat.pair n m) = 1 ↔ ∃ k, P.X k ⊆ P.X n ∩ P.X m) :
    ∀ (l : List ℕ) (r : ℕ), P.X (l.foldl (myStep P qChar cons) r) ⊆ P.X r := by sorry
