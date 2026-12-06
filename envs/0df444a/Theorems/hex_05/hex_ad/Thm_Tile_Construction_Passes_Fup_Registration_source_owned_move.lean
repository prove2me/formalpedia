-- Prove2me | Theorems.hex_05.hex_ad.Thm_Tile_Construction_Passes_Fup_Registration_source_owned_move
-- name    : Tile.Construction.Passes.Fup.Registration.source_owned_move
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:07:27.958515+00:00
-- url     : https://prove2.me/theorems/05ad0ee0-bcdc-52b5-8831-5a0da958547f
-- title:
--   Lemma source_owned_move (Passes.Fup.Registration)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Fup.Registration.source_owned_move` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Fup.Registration`). Source docstring: Every emitted tile is an installed owned FUP row. The payload and physical rendering are the original source entries, not inferred labels. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Fup/Registration.lean#L141

import Definitions.hex_91.hex_1e.Def_Tile_Construction_Passes_Cbp_MaterialStep_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Fup.Registration

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (pos xm xp ym yp zm zp)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain Tile.Construction.Tower.BirthStep

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Cbp.MaterialStep

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Passes.Fup.PieceGenerated

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N tileRows

theorem source_owned_move {root : Dispatch.Root} {s : Dispatch.SourcePiece}
    (source : FupSource root s) (m : StringMove) (member : m ∈ s.moves) :
    ∃ t : Tile.Construction.Passes.Fup.PieceGenerated.PhysicalTile,
      t ∈ Tile.Construction.Passes.Fup.Restrict.fupFamily.stock ∧ m.2 =
          Dispatch.fupTile root.side t := by sorry

end

end Registration

end Fup

end Passes

end Construction

end Tile
