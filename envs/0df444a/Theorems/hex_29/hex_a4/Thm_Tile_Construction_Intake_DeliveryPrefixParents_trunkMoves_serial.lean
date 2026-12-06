-- Prove2me | Theorems.hex_29.hex_a4.Thm_Tile_Construction_Intake_DeliveryPrefixParents_trunkMoves_serial
-- name    : Tile.Construction.Intake.DeliveryPrefixParents.trunkMoves_serial
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:03:45.7628+00:00
-- url     : https://prove2.me/theorems/29a4d765-ff8c-5a0d-85f6-cde4bb8b49ee
-- title:
--   Lemma trunkMoves_serial (Intake.DeliveryPrefixParents)
-- statement:
--   Auxiliary lemma `Tile.Construction.Intake.DeliveryPrefixParents.trunkMoves_serial` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Intake.DeliveryPrefixParents`). Source docstring: Every consecutive tile in the full dispatch trunk has its positive physical parent link. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Intake/DeliveryPrefixParents.lean#L360

import Definitions.hex_95.hex_d5.Def_Tile_Construction_Intake_ProspectiveReceiver_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryPrefixParents

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Intake.DeliveryMoves

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame StringMove cbpData cbpStationOrigin)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root CbpExit SourcePiece)

open Tile.Construction.Intake.DeliveryLinks (Move Serial SLink Linked)

open Tile.Construction.Passes.Fup.Links (Seam)

open Tile.Construction.Passes.Cbp.StationLinks (stationMoves)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

theorem trunkMoves_serial (root : Root) (bay : Fin 3) : Serial (trunkMoves root bay) := by sorry

end

end DeliveryPrefixParents

end Intake

end Construction

end Tile
