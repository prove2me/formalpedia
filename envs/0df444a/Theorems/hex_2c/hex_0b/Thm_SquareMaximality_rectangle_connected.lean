-- Prove2me | Theorems.hex_2c.hex_0b.Thm_SquareMaximality_rectangle_connected
-- name    : SquareMaximality.rectangle_connected
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:59:50.680194+00:00
-- url     : https://prove2.me/theorems/2c0b00ba-14ad-54db-a783-f7a74e62966d
-- title:
--   Square Maximality: rectangle connected
-- statement:
--   Every positive-size translated rectangle has a connected induced grid.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Infrastructure.lean#L294-L297
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Infrastructure.lean#L294-L297

import Definitions.hex_9e.hex_d0.Def_SquareMaximality_Graph
import Definitions.hex_ae.hex_d8.Def_SquareMaximality_Infrastructure
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SimpleGraph

theorem SquareMaximality.rectangle_connected (a b : ℤ) {r s : ℕ} (hr : 0 < r) (hs : 0 < s) :
    (inducedGrid (rectangle a b r s)).Connected := by sorry
