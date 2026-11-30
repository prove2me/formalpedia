-- Prove2me | Theorems.hex_47.hex_c8.Thm_Scott1980_Neighborhood_P0_X
-- name    : Scott1980.Neighborhood.P0_X
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:54:18.823976+00:00
-- url     : https://prove2.me/theorems/47c8f037-e1ad-5ac2-b365-538631bb5871
-- title:
--   Neighborhood: P0 X
-- statement:
--   The Neighborhood construction uses the P0 X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88b.lean#L89-L89
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88b.lean#L89-L89

import Definitions.hex_da.hex_40.Def_Scott1980_Neighborhood_DAtomDecidable
import Definitions.hex_bf.hex_1c.Def_Scott1980_Neighborhood_SplitU
import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)

theorem Scott1980.Neighborhood.P0_X (n : ℕ) : (P0 P).X n = P.X (eIdx P n) := by sorry

attribute [defeq] Scott1980.Neighborhood.P0_X
