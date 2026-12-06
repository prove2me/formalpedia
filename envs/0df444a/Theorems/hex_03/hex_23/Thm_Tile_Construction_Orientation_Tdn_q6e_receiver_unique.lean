-- Prove2me | Theorems.hex_03.hex_23.Thm_Tile_Construction_Orientation_Tdn_q6e_receiver_unique
-- name    : Tile.Construction.Orientation.Tdn.q6e_receiver_unique
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:13:39.155075+00:00
-- url     : https://prove2.me/theorems/0323fffe-2662-5735-b1b3-944c09d690d3
-- title:
--   Lemma q6e_receiver_unique (Orientation.Tdn)
-- statement:
--   Auxiliary lemma `Tile.Construction.Orientation.Tdn.q6e_receiver_unique` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Orientation.Tdn`). Source docstring: **Q6E receiver of the launch label.** The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/Tdn.lean#L962

import Definitions.hex_71.hex_1c.Def_Tile_Construction_Orientation_Tdn
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Orientation.Tdn

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock nonblank)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

section LaunchReceiver

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Prefix.EvenStation

end LaunchReceiver

section LaunchExtras

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Store Tile.Construction.Prefix.NativeReturn

open Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station Tile.Construction.Prefix.Tail Tile.Construction.Prefix.Guide

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Prefix.EvenStation

end LaunchExtras

section LaunchInstalled

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.State

open Tile.Construction.Labels.Inventory (Fam)

theorem q6e_receiver_unique (turn frame : Fin 4) (tile : PhysicalTile 3 String)
    (ht : tile ∈ (Tile.Construction.FrameZero.ProbeTailOwnFibre.installed
      (Tile.Construction.Labels.Inventory.r5Inventory.family (Fam.q6e frame))).stock)
    (hf : tile zm = some (Tile.Construction.Frames.Frozen.label turn launchQ)) :
    tile = Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.ordinaryHead false turn := by sorry

end LaunchInstalled

end Tdn

end Orientation

end Construction

end Tile
