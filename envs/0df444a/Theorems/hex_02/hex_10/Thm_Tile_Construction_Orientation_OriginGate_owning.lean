-- Prove2me | Theorems.hex_02.hex_10.Thm_Tile_Construction_Orientation_OriginGate_owning
-- name    : Tile.Construction.Orientation.OriginGate.owning
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T11:38:52.530253+00:00
-- url     : https://prove2.me/theorems/0210f31e-29be-502d-84a5-8ebc95ec93dc
-- title:
--   Lemma owning (Orientation.OriginGate)
-- statement:
--   Auxiliary lemma `Tile.Construction.Orientation.OriginGate.owning` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Orientation.OriginGate`). Source docstring: Whole-stock ownership is obtained before any numeric inverse. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/OriginGate.lean#L159

import Definitions.hex_40.hex_3a.Def_Tile_Construction_Orientation_OriginGate
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Orientation.OriginGate

open Tile.ATAM Tile.Geometry Tile.Checker Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Select.Select (Row Slot Label PTile Data Mode Kind evalSel)

open Tile.Construction.Family.SelectKeyedRoute (xm xp ym yp zm zp)

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Native.SelectClassifier (renderSelect)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock Data.stock Data.rows
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

theorem owning (side : Fin 4) (u : PhysicalTile 3 String)
    (hu : u∈starInventory.stock) (hf : u zm=some (label side)) :
    u∈(Tile.Construction.Family.Select.physicalFamily side).stock := by sorry

end OriginGate

end Orientation

end Construction

end Tile
