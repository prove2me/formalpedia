-- Prove2me | Theorems.hex_21.hex_f4.Thm_Tile_Construction_Orientation_SelectHeader_next_nonblank
-- name    : Tile.Construction.Orientation.SelectHeader.next_nonblank
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:20:15.094392+00:00
-- url     : https://prove2.me/theorems/21f4c12a-0f70-4c9f-946e-31258283118f
-- title:
--   Lemma next_nonblank (Orientation.SelectHeader)
-- statement:
--   Auxiliary lemma `Tile.Construction.Orientation.SelectHeader.next_nonblank` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Orientation.SelectHeader`). The formal statement is the source declaration verbatim. A definition of the construction uses this lemma, so it is published as a node and the definition imports it.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/SelectHeader.lean#L333

import Definitions.hex_3b.hex_c3.Def_Tile_Construction_Orientation_SelectHeader
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Orientation.SelectHeader

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select Tile.Construction.Passes.Choice

open Tile.Construction.Native.SelectClassifier Tile.Construction.Labels.SelExhaustion

open Tile.Construction.Select.CertNative

open Tile.Construction.Orientation.Projection

open Tile.Construction.Passes.Delay.Control Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Passes.Delay.DepositRepairInternal

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N
      Tile.Construction.Platform.Construction.simulator

theorem next_nonblank (k : Fin 4) :
    Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.nonblank (nextTile k) = true := by sorry

end SelectHeader

end Orientation

end Construction

end Tile
