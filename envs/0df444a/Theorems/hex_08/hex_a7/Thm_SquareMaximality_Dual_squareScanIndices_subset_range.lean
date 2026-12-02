-- Prove2me | Theorems.hex_08.hex_a7.Thm_SquareMaximality_Dual_squareScanIndices_subset_range
-- name    : SquareMaximality.Dual.squareScanIndices_subset_range
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:28:04.333448+00:00
-- url     : https://prove2.me/theorems/08a7df14-458d-5a85-97e1-3f10a37a4c22
-- title:
--   Dual: square Scan Indices subset range
-- statement:
--   Every scan index belongs to the full prefix-index range.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappBulkGeometry.lean#L234-L243
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappBulkGeometry.lean#L234-L243

import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
import Definitions.hex_a4.hex_c9.Def_SquareMaximality_Dual_TappBulkGeometry
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual

theorem SquareMaximality.Dual.squareScanIndices_subset_range
    (z : Boundary.LatticePoint) {n X Y : ℕ}
    (hx : z.1 + 1 < X) (hy : z.2 + 1 < Y)
    (hX : X ≤ n) (hY : Y ≤ n) :
    squareScanIndices z hx hy hX hY ⊆
      Finset.range (Fintype.card (Fin n × Fin n)) := by sorry
