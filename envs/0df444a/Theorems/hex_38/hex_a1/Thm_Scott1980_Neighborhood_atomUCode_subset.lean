-- Prove2me | Theorems.hex_38.hex_a1.Thm_Scott1980_Neighborhood_atomUCode_subset
-- name    : Scott1980.Neighborhood.atomUCode_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:57:28.208897+00:00
-- url     : https://prove2.me/theorems/38a17e9f-5a8e-55ea-bc71-2564bb78aedb
-- title:
--   Neighborhood: atom UCode subset
-- statement:
--   **Monotonicity**: as long as the depth-`(n+1)` atom is still non-empty, its `U`-code's
--   neighbourhood shrinks from (or coincides with) the depth-`n` one — either the "carry unchanged"
--   branch fires (equality) or a genuine `splitULeft`/`splitURight` fires (strict `⊆`, `UX_splitULeft`/
--   `UX_splitURight`). Mirrors `split_fst_subset`/`split_snd_subset` from the abstract `Theorem88.lean`
--   account, but unconditionally true here since `splitULeft`/`splitURight` need no side hypotheses.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L585-L607
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L585-L607

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.atomUCode_subset {n k : ℕ} (h : atomUEmpty P (n + 1) k = 0) :
    UX (atomUCode P (n + 1) k) ⊆ UX (atomUCode P n k) := by sorry
