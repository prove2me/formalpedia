-- Prove2me | Theorems.hex_48.hex_3e.Thm_Scott1980_Neighborhood_primrec_meetStepCode
-- name    : Scott1980.Neighborhood.primrec_meetStepCode
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:13:15.937301+00:00
-- url     : https://prove2.me/theorems/483e4771-8e6e-530f-8a8c-c723875e4754
-- title:
--   Neighborhood: primrec meet Step Code
-- statement:
--   The Neighborhood construction uses the primrec meet Step Code property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/DAtomDecidable.lean#L275-L296
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/DAtomDecidable.lean#L275-L296

import Definitions.hex_9f.hex_6d.Def_Scott1980_Neighborhood_Theorem88a
import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_da.hex_40.Def_Scott1980_Neighborhood_DAtomDecidable
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable (cons : ℕ → ℕ)

theorem Scott1980.Neighborhood.primrec_meetStepCode (hconsp : Nat.Primrec cons) : Nat.Primrec (meetStepCode P cons) := by sorry
