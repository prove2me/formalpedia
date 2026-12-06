-- Prove2me | Theorems.hex_01.hex_7e.Thm_Tile_Construction_Orientation_Fan_hinOK
-- name    : Tile.Construction.Orientation.Fan.hinOK
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:00:10.774386+00:00
-- url     : https://prove2.me/theorems/017e0d3c-c1e3-5b06-a37f-9dc8b0313a96
-- title:
--   Lemma hinOK (Orientation.Fan)
-- statement:
--   Auxiliary lemma `Tile.Construction.Orientation.Fan.hinOK` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Orientation.Fan`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/Fan.lean#L389

import Definitions.hex_41.hex_8a.Def_Tile_Construction_Orientation_Projection_grp
import Definitions.hex_49.hex_c6.Def_Tile_Construction_Orientation_Fan
import Definitions.hex_aa.hex_d1.Def_Tile_Construction_Passes_Fan_SpellInj
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Orientation.Fan

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Labels.Inventory

open Tile.Construction.Passes.Fan.Core

open Tile.Construction.Family.OwnedCore (HeadIn)

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock nonblank)

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Passes.Fan.SpellWord (fanTok bfTok)

open Tile.Construction.Passes.Fan.SpellInj (Apart)

attribute [local irreducible] Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairStock.E
    Tile.Construction.Passes.Delay.DepositRepairStock.N starInventory

theorem hinOK : ∀ s : Src, ¬ Tile.Construction.Orientation.Cone.PortFace (tileRaw s) (input s) := by sorry

end Fan

end Orientation

end Construction

end Tile
