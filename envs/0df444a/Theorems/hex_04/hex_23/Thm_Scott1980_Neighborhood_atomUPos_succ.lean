-- Prove2me | Theorems.hex_04.hex_23.Thm_Scott1980_Neighborhood_atomUPos_succ
-- name    : Scott1980.Neighborhood.atomUPos_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:57:00.402332+00:00
-- url     : https://prove2.me/theorems/04232cc9-7856-5161-b3ed-43f3c2aaa80c
-- title:
--   Neighborhood: atom UPos succ
-- statement:
--   `atomUPos`/`atomUNeg` step by prepending the new index `n` on whichever side `deltaOf k n`
--   selects, exactly mirroring `genAtom`'s own step.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L372-L379
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L372-L379

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.atomUPos_succ (k n : ℕ) :
    atomUPos P (n + 1) k =
      selectFn ((k / 2 ^ n) % 2) (Nat.pair n (atomUPos P n k) + 1) (atomUPos P n k) := by sorry
