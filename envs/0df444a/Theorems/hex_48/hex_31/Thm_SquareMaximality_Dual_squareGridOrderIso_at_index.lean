-- Prove2me | Theorems.hex_48.hex_31.Thm_SquareMaximality_Dual_squareGridOrderIso_at_index
-- name    : SquareMaximality.Dual.squareGridOrderIso_at_index
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:24:08.098349+00:00
-- url     : https://prove2.me/theorems/4831c79d-2046-5f1f-836f-9ae983760e76
-- title:
--   Dual: square Grid Order Iso at index
-- statement:
--   Looking up the canonical enumeration at a vertex's index returns that
--   vertex.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappBulkGeometry.lean#L137-L140
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappBulkGeometry.lean#L137-L140

import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
import Definitions.hex_a4.hex_c9.Def_SquareMaximality_Dual_TappBulkGeometry
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual

theorem SquareMaximality.Dual.squareGridOrderIso_at_index {n : ℕ} (p : Fin n × Fin n) :
    (wordsOnPageOrderIso (squareGridCoord n)).toEquiv
      ⟨squareGridIndex p, squareGridIndex_lt p⟩ = p := by sorry
