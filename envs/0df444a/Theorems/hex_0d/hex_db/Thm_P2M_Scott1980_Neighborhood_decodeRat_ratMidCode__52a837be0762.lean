-- Prove2me | Theorems.hex_0d.hex_db.Thm_P2M_Scott1980_Neighborhood_decodeRat_ratMidCode__52a837be0762
-- name    : P2M_Scott1980_Neighborhood_decodeRat_ratMidCode__52a837be0762
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:03:09.112136+00:00
-- url     : https://prove2.me/theorems/0ddb2a8a-c5d1-5c88-a9f5-19c217ae7eca
-- title:
--   P2 M Scott1980 Neighborhood decode Rat rat Mid Code  52a837be0762: P2 M Scott1980 Neighborhood decode Rat rat Mid Code  52a837be0762
-- statement:
--   **`decodeRat_ratMidCode`, un-paired**: lets callers apply it to an arbitrary code `e`
--   (typically itself obtained by decoding a list, e.g. `firstElemCode`) without first having to
--   rewrite `e` as `Nat.pair e.unpair.1 e.unpair.2` in the ambient goal — doing that rewrite directly
--   on a term still containing `e` risks the `whnf`-blowup this project has hit before whenever `e`
--   is (or unfolds to) a large composite expression.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RationalPrimrec.lean#L304-L307
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RationalPrimrec.lean#L304-L307

import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem P2M_Scott1980_Neighborhood_decodeRat_ratMidCode__52a837be0762 (e : ℕ) :
    decodeRat (ratMidCode e) = (decodeRat e.unpair.1 + decodeRat e.unpair.2) / 2 := by sorry

alias «Scott1980».«Neighborhood».«decodeRat_ratMidCode'» := P2M_Scott1980_Neighborhood_decodeRat_ratMidCode__52a837be0762
