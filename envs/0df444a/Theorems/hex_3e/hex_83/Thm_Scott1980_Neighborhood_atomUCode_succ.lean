-- Prove2me | Theorems.hex_3e.hex_83.Thm_Scott1980_Neighborhood_atomUCode_succ
-- name    : Scott1980.Neighborhood.atomUCode_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:55:01.690583+00:00
-- url     : https://prove2.me/theorems/3e834673-cc36-5e7c-92f9-f320a6a1f709
-- title:
--   Neighborhood: atom UCode succ
-- statement:
--   The Neighborhood construction uses the atom UCode succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L475-L488
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean#L475-L488

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.atomUCode_succ (k n : ℕ) :
    atomUCode P (n + 1) k =
      selectFn ((k / 2 ^ n) % 2)
        (selectFn (datomDec P (Nat.pair (Nat.pair n (atomUPos P n k) + 1) (atomUNeg P n k))) 0
          (selectFn (datomDec P (Nat.pair (atomUPos P n k) (Nat.pair n (atomUNeg P n k) + 1)))
            (atomUCode P n k) (splitULeft (atomUCode P n k))))
        (selectFn (datomDec P (Nat.pair (atomUPos P n k) (Nat.pair n (atomUNeg P n k) + 1))) 0
          (selectFn (datomDec P (Nat.pair (Nat.pair n (atomUPos P n k) + 1) (atomUNeg P n k)))
            (atomUCode P n k) (splitURight (atomUCode P n k)))) := by sorry
