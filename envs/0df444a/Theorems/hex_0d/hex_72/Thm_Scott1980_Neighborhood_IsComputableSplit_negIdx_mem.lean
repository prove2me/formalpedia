-- Prove2me | Theorems.hex_0d.hex_72.Thm_Scott1980_Neighborhood_IsComputableSplit_negIdx_mem
-- name    : Scott1980.Neighborhood.IsComputableSplit.negIdx_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:15:32.516347+00:00
-- url     : https://prove2.me/theorems/0d7216f9-96a8-51f7-b3a8-1f89028a0196
-- title:
--   Is Computable Split: neg Idx mem
-- statement:
--   The split's second output is a genuine `W`-neighbourhood whenever it is non-empty.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812d.lean#L729-L732
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812d.lean#L729-L732

import Definitions.hex_30.hex_7a.Def_Scott1980_Neighborhood_Exercise812c
import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_df.hex_1d.Def_Scott1980_Neighborhood_Exercise718
import Definitions.hex_0f.hex_17.Def_Scott1980_Neighborhood_Exercise812d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap Exercise718
open Scott1980.Neighborhood.IsComputableSplit
variable {α γ : Type*} {V : NeighborhoodSystem α} {W : NeighborhoodSystem γ}
  {P : ComputablePresentation V} {Q : ComputablePresentation W}
  {split : Set α → Set γ → Set α → Set γ × Set γ}

theorem Scott1980.Neighborhood.IsComputableSplit.negIdx_mem (h : IsComputableSplit P Q split) (n m k : ℕ)
    (hne : (split (P.X n) (Q.X m) (P.X k)).2 ≠ ∅) :
    W.mem (split (P.X n) (Q.X m) (P.X k)).2 := by sorry
