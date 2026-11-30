-- Prove2me | Theorems.hex_1d.hex_dd.Thm_Scott1980_Neighborhood_primrec_DAtomEmptyChar
-- name    : Scott1980.Neighborhood.primrec_DAtomEmptyChar
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:13:24.418787+00:00
-- url     : https://prove2.me/theorems/1dddae99-68b2-5fc1-87cd-d172e5115564
-- title:
--   Neighborhood: primrec DAtom Empty Char
-- statement:
--   The Neighborhood construction uses the primrec DAtom Empty Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/DAtomDecidable.lean#L338-L357
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/DAtomDecidable.lean#L338-L357

import Definitions.hex_9f.hex_6d.Def_Scott1980_Neighborhood_Theorem88a
import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_da.hex_40.Def_Scott1980_Neighborhood_DAtomDecidable
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable (cons : ℕ → ℕ)
variable (incl : ℕ → ℕ)

theorem Scott1980.Neighborhood.primrec_DAtomEmptyChar (hconsp : Nat.Primrec cons) (hinclp : Nat.Primrec incl) :
    Nat.Primrec (fun t => DAtomEmptyChar P cons incl t.unpair.1 t.unpair.2) := by sorry
