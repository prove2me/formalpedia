-- Prove2me | Theorems.hex_08.hex_99.Thm_SquareMaximality_ClosedWalk_card_markedBridge
-- name    : SquareMaximality.ClosedWalk.card_markedBridge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:29:31.740069+00:00
-- url     : https://prove2.me/theorems/08995964-b273-5e02-b302-926fb9e5c907
-- title:
--   Closed Walk: card marked Bridge
-- statement:
--   Cardinality form of the reflection/visited-level identity.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Marked.lean#L171-L173
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/ClosedWalk/Marked.lean#L171-L173

import Definitions.hex_42.hex_40.Def_SquareMaximality_ClosedWalk_FirstHit
import Definitions.hex_dc.hex_7a.Def_SquareMaximality_ClosedWalk_Marked
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk

theorem SquareMaximality.ClosedWalk.card_markedBridge (a : ℕ) : Fintype.card (MarkedBridge a) = 2 ^ (2 * a) := by sorry
