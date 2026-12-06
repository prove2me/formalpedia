-- Prove2me | Theorems.hex_1d.hex_08.Thm_Tile_Construction_Orientation_OrientationCertificate_tdnChild_src
-- name    : Tile.Construction.Orientation.OrientationCertificate.tdnChild_src
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:55:50.834217+00:00
-- url     : https://prove2.me/theorems/1d087997-c579-5f69-9c72-56aaf11e3c59
-- title:
--   Lemma tdnChild_src (Orientation.OrientationCertificate)
-- statement:
--   Auxiliary lemma `Tile.Construction.Orientation.OrientationCertificate.tdnChild_src` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Orientation.OrientationCertificate`). Source docstring: **The TDM block's first-TDN child is a TDN source.** The exact first LO3 tile `Tile.Construction.Frames.Frozen.tile f (firstLO3 0 p)` is the station source of the first entry of pass `0`, parity `p`, bit `false`; its designated input is `zm`. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/OrientationCertificate.lean#L564

import Definitions.hex_c3.hex_1b.Def_Tile_Construction_Orientation_Tdm
import Definitions.hex_71.hex_1c.Def_Tile_Construction_Orientation_Tdn
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Orientation.OrientationCertificate

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositRepairStock (starInventory)

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic (nonblankStock ordinaryHead)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N
  Tile.Construction.Platform.Construction.simulator
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem tdnChild_src (u : PhysicalTile 3 String) (e : Direction 3)
    (h : Tile.Construction.Orientation.Tdm.TdnChild u e) :
    ∃ s' : Tile.Construction.Orientation.Tdn.Src,
      Tile.Construction.Orientation.Tdn.tileRaw s' = u ∧ e.opposite =
          Tile.Construction.Orientation.Tdn.input s' := by sorry

end OrientationCertificate

end Orientation

end Construction

end Tile
