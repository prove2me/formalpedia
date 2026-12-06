-- Prove2me | Theorems.hex_05.hex_fc.Thm_Tile_Construction_Orientation_OrientationCertificate_hinOK
-- name    : Tile.Construction.Orientation.OrientationCertificate.hinOK
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-28T11:31:22.528953+00:00
-- url     : https://prove2.me/theorems/05fce540-4ede-5eae-9275-4ab4a99c550b
-- title:
--   Lemma hinOK (Orientation.OrientationCertificate)
-- statement:
--   Auxiliary lemma `Tile.Construction.Orientation.OrientationCertificate.hinOK` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Orientation.OrientationCertificate`). Source docstring: **No source input is a seed port face** (the `hinOK` clause of `valid`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Orientation/OrientationCertificate.lean#L278

import Definitions.hex_22.hex_68.Def_Tile_Construction_Orientation_OrientationCertificate_part2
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

theorem hinOK : ∀ s : Src, ¬ Tile.Construction.Orientation.Cone.PortFace (tile s).val (input s) := by sorry

end OrientationCertificate

end Orientation

end Construction

end Tile
