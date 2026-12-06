-- Prove2me | Theorems.hex_30.hex_60.Thm_Tile_Construction_Intake_DeliveryPrefixStock_sourcePiece_stock_of_at
-- name    : Tile.Construction.Intake.DeliveryPrefixStock.sourcePiece_stock_of_at
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:31:00.094021+00:00
-- url     : https://prove2.me/theorems/306055d3-e5db-5689-9b23-4ae31ec9b464
-- title:
--   Lemma sourcePiece_stock_of_at (Intake.DeliveryPrefixStock)
-- statement:
--   Auxiliary lemma `Tile.Construction.Intake.DeliveryPrefixStock.sourcePiece_stock_of_at` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Intake.DeliveryPrefixStock`). Source docstring: Every actual arm source piece is installed. `At` supplies the positive word length needed by whole-pass and keyed-route coverage. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Intake/DeliveryPrefixStock.lean#L1151

import Definitions.hex_10.hex_0e.Def_Tile_Construction_Passes_Out_OutgoingEnvelope_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Intake.DeliveryPrefixStock

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Passes.Out.OutgoingSource (NativeFrame WordVersion EntryRef cbpData)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root CbpExit keyId)

open Tile.Construction.Intake.DeliveryLinks (Move)

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

variable {G : (simulator code hcode hseed).State} {alpha : (code.system hcode).State}

variable {cert : LineageCertificate code hcode hseed G alpha} {x : Position 2}
  {u : TileType 2 (GluePort code.Label)}

open Tile.Construction.Passes.Delay.Control (Mode Parity DKey keyOf)

open Tile.Construction.Passes.Delay.Core (Label)

open Tile.Construction.Passes.Out.OutgoingSource (SourcePiece DelayRun Engine delayTile columnOrigin)

theorem sourcePiece_stock_of_at {n : Nat} {root : Root} {bay : Fin 3}
    {s idx i : Nat} (P : SourcePiece) (frame : NativeFrame)
    (hA : Tile.Construction.Passes.Out.OutgoingEnvelope.At n root bay s idx i P.context frame) :
    ∀ m ∈ P.moves frame.turn, m.2 ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by sorry

end

end DeliveryPrefixStock

end Intake

end Construction

end Tile
