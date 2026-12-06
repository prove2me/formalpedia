-- Prove2me | Theorems.hex_39.hex_41.Thm_Tile_Construction_Head_ContactEven_F_no_receiver
-- name    : Tile.Construction.Head.ContactEven.F_no_receiver
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T18:31:03.991083+00:00
-- url     : https://prove2.me/theorems/3941f3a2-2763-52f2-954f-b920d09198c1
-- title:
--   Lemma F_no_receiver (Head.ContactEven)
-- statement:
--   Auxiliary lemma `Tile.Construction.Head.ContactEven.F_no_receiver` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Head.ContactEven`). Source docstring: Complete installed F exclusion, including the actual runtime image and any P5-replaced face. Source and query frames are independent. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Head/ContactEven.lean#L36

import Definitions.hex_41.hex_8a.Def_Tile_Construction_Orientation_Projection_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Head.ContactEven

open Tile.ATAM Tile.Geometry Tile.Simulation Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Out.OutgoingSource.PaperStatic Tile.Construction.Orientation.Heads

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N

theorem F_no_receiver (frame turn : Fin 4) (tile : PhysicalTile 3 String)
    (ht : tile ∈ (Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.family
        (.f frame)).stock)
    (e : Direction 3) :
    tile e ≠ some (Tile.Construction.Frames.Frozen.label turn (outputLabel false)) := by sorry

end ContactEven

end Head

end Construction

end Tile
