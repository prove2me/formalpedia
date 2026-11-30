-- Prove2me | Theorems.hex_03.hex_d6.Thm_Scott1980_Neighborhood_atomUCodeState_succ
-- name    : Scott1980.Neighborhood.atomUCodeState_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:55:36.40215+00:00
-- url     : https://prove2.me/theorems/03d6c10c-8e84-5232-a00f-ccc5235e3b52
-- title:
--   Neighborhood: atom UCode State succ
-- statement:
--   **Unfolding `atomUCodeState` one step.**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L351-L355
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L351-L355

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.atomUCodeState_succ (k n : ℕ) :
    atomUCodeState P (Nat.pair k (n + 1)) =
      atomStep (datomDec P) (Nat.pair k (Nat.pair n (atomUCodeState P (Nat.pair k n)))) := by sorry
