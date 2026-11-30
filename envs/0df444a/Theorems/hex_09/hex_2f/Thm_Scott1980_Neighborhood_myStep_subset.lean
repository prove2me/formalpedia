-- Prove2me | Theorems.hex_09.hex_2f.Thm_Scott1980_Neighborhood_myStep_subset
-- name    : Scott1980.Neighborhood.myStep_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:14:12.962789+00:00
-- url     : https://prove2.me/theorems/092f0359-8ba1-5d87-988b-f539a2653000
-- title:
--   Neighborhood: my Step subset
-- statement:
--   **One step of `myStep` only shrinks the presented set.**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88l.lean#L67-L77
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88l.lean#L67-L77

import Definitions.hex_ad.hex_77.Def_Scott1980_Neighborhood_Theorem88k
import Definitions.hex_24.hex_64.Def_Scott1980_Neighborhood_Theorem88l
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α} (P : ComputablePresentation V)
  (qChar cons : ℕ → ℕ)
variable {P qChar cons}

theorem Scott1980.Neighborhood.myStep_subset
    (hcons : ∀ n m, cons (Nat.pair n m) = 1 ↔ ∃ k, P.X k ⊆ P.X n ∩ P.X m) (r e : ℕ) :
    P.X (myStep P qChar cons r e) ⊆ P.X r := by sorry
