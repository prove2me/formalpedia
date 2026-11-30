-- Prove2me | Theorems.hex_05.hex_17.Thm_Scott1980_Neighborhood_primrec_splitULeft
-- name    : Scott1980.Neighborhood.primrec_splitULeft
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:03:50.291925+00:00
-- url     : https://prove2.me/theorems/0517cc61-bbb4-5208-83cc-b25d369dd28c
-- title:
--   Neighborhood: primrec split ULeft
-- statement:
--   The Neighborhood construction uses the primrec split ULeft property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitU.lean#L214-L216
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/SplitU.lean#L214-L216

import Definitions.hex_9a.hex_88.Def_Scott1980_Neighborhood_UComputablePresentation
import Definitions.hex_bf.hex_1c.Def_Scott1980_Neighborhood_SplitU
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive NeighborhoodSystem

theorem Scott1980.Neighborhood.primrec_splitULeft : Nat.Primrec splitULeft := by sorry
