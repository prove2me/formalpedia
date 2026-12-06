-- Prove2me | Theorems.hex_15.hex_4a.Thm_Tile_Construction_Orientation_StationPort_hinOK_station
-- name    : Tile.Construction.Orientation.StationPort.hinOK_station
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:33:37.384574+00:00
-- url     : https://prove2.me/theorems/154a7efe-c956-5bb6-a8db-81d25106cbe4
-- title:
--   Lemma hinOK_station (Orientation.StationPort)
-- statement:
--   Auxiliary lemma `Tile.Construction.Orientation.StationPort.hinOK_station` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Orientation.StationPort`). Source docstring: **No odd-station input is a seed port face.** The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/StationPort.lean#L241

import Definitions.hex_10.hex_0c.Def_Tile_Construction_Prefix_HeadReaderStation
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Orientation.StationPort

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Prefix.StationRoute

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Prefix.HeadReaderStation (one_lt)

open Tile.Construction.Orientation.OddCore (Src tileRaw input)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem hinOK_station (turn : Fin 4) (s : State) (b : Bool) (k : ℕ)
    (hk : k < (route s b).length) :
    ¬ Tile.Construction.Orientation.Cone.PortFace (tileRaw (.station turn s b k hk))
      (input (.station turn s b k hk)) := by sorry

end StationPort

end Orientation

end Construction

end Tile
