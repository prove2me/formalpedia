-- Prove2me | Theorems.hex_2b.hex_76.Thm_P2M_Scott1980_Neighborhood_ratLtCode_recDecidable__d515a3f67a72
-- name    : P2M_Scott1980_Neighborhood_ratLtCode_recDecidable__d515a3f67a72
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:37:51.623587+00:00
-- url     : https://prove2.me/theorems/2b764c96-75c5-57db-8a74-8b59ae3d9c68
-- title:
--   P2 M Scott1980 Neighborhood rat Lt Code rec Decidable  d515a3f67a72: P2 M Scott1980 Neighborhood rat Lt Code rec Decidable  d515a3f67a72
-- statement:
--   **`<` on rational codes is recursively decidable.** Packaged as `RecDecidable₂` (rather than the
--   raw `{0,1}` characteristic `ratLtCode`) so it composes directly with `Recursive.lean`'s closure
--   lemmas (`.not`, `.and`, `.bExistsList`, `.swap`, ...).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RationalPrimrec.lean#L181-L184
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RationalPrimrec.lean#L181-L184

import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
import Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Domain.Recursive

theorem P2M_Scott1980_Neighborhood_ratLtCode_recDecidable__d515a3f67a72 : RecDecidable₂ (fun c1 c2 => decodeRat c1 < decodeRat c2) := by sorry

alias «Scott1980».«Neighborhood».«ratLtCode_recDecidable₂» := P2M_Scott1980_Neighborhood_ratLtCode_recDecidable__d515a3f67a72
