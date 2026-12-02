-- Prove2me | Theorems.hex_05.hex_50.Thm_SquareMaximality_IsRectHull_translate_to_origin
-- name    : SquareMaximality.IsRectHull.translate_to_origin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:00:29.568828+00:00
-- url     : https://prove2.me/theorems/0550302e-55cd-5a25-bd47-1e43efaae5a0
-- title:
--   Is Rect Hull: translate to origin
-- statement:
--   Normalizing a rectangular hull by translating its base point to the
--   origin preserves the hull dimensions and all four side witnesses.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Normalization.lean#L50-L80
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Normalization.lean#L50-L80

import Definitions.hex_ae.hex_d8.Def_SquareMaximality_Infrastructure
import Definitions.hex_e2.hex_ff.Def_SquareMaximality_Hull
import Definitions.hex_f8.hex_39.Def_SquareMaximality_Normalization
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality

theorem SquareMaximality.IsRectHull.translate_to_origin
    {S : Finset Point} {a b : ℤ} {r s : ℕ}
    (hHull : IsRectHull S a b r s) :
    IsRectHull (translateFinset (-a) (-b) S) 0 0 r s := by sorry
