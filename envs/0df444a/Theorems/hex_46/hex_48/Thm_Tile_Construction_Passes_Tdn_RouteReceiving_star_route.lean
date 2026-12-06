-- Prove2me | Theorems.hex_46.hex_48.Thm_Tile_Construction_Passes_Tdn_RouteReceiving_star_route
-- name    : Tile.Construction.Passes.Tdn.RouteReceiving.star_route
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T08:02:00.157745+00:00
-- url     : https://prove2.me/theorems/4648921f-9e56-5af6-8f47-42d8cc6b4edc
-- title:
--   Lemma star_route (Passes.Tdn.RouteReceiving)
-- statement:
--   Auxiliary lemma `Tile.Construction.Passes.Tdn.RouteReceiving.star_route` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Passes.Tdn.RouteReceiving`). Source docstring: An actual original route receiving entry identifies the entire physical receiver in the repaired stock, with its original pass/parity and frame. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Tdn/RouteReceiving.lean#L1803

import Definitions.hex_61.hex_ba.Def_Tile_Construction_Passes_Delay_DepositRepairContacts_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.N
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock

namespace Tile.Construction.Passes.Tdn.RouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.Lift1J (Ent LL inLab relabel)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR eT eLo eW eH allE inLabR roleTileL spellT)

open Tile.Construction.Passes.Tdn.StructJ (tag entsN spellN spellG)

open Tile.Construction.Passes.Tdn.RouteOrient (rTile)

end Tile.Construction.Passes.Tdn.RouteReceiving

namespace Tile.Construction.Passes.Tdn.RouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (zm xp)

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.Lift1J (LL Ent relabel inLab readerTileL)

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.StructJ (GLab tag entsN spellG)

open Tile.Construction.Passes.Tdn.StationOrient (strTile)

end Tile.Construction.Passes.Tdn.RouteReceiving

namespace Tile.Construction.Passes.Tdn.RouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1J (Ent LL inLab relabel)

end Tile.Construction.Passes.Tdn.RouteReceiving

namespace Tile.Construction.Passes.Tdn.RouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR inLabR spellT)

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

end Tile.Construction.Passes.Tdn.RouteReceiving

namespace Tile.Construction.Passes.Tdn.RouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Lift.SpellFaithful (NotShear)

open Tile.Construction.Family.OwnedCore

end Tile.Construction.Passes.Tdn.RouteReceiving

namespace Tile.Construction.Passes.Tdn.RouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Checker.TreeStock (zm)

end Tile.Construction.Passes.Tdn.RouteReceiving

namespace Tile.Construction.Passes.Tdn.RouteReceiving.CatalogueComplement

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Lift.Lift1RouteJ (LR)

open Tile.Construction.Passes.Tdn.RouteJ (EntR inLabR spellT)

open Tile.Construction.Passes.Tdn.Core (Pass)

open Tile.Construction.Passes.Lift.SpellFaithful (NotShear Shallow)

open Tile.Construction.Family.OwnedCore Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Family.OwnedFamGroupA Tile.Construction.Family.OwnedFamGroupB

open Tile.Construction.Family.OwnedFamRet Tile.Construction.Family.OwnedFamCbp

end Tile.Construction.Passes.Tdn.RouteReceiving.CatalogueComplement

namespace Tile.Construction.Passes.Tdn.RouteReceiving

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

theorem star_route (j : Tile.Construction.Passes.Tdn.Core.Pass) (p : Bool)
    (en : Tile.Construction.Passes.Tdn.RouteJ.EntR) (hen : en ∈ actualE) (f : Fin 4)
    (u : PhysicalTile 3 String)
        (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (face : u (Tile.Construction.Travel.TrvStationOrient.rot f en.ind) =
      some (Tile.Construction.Frames.Frozen.label f (Tile.Construction.Passes.Tdn.RouteJ.spellT j p
          (Tile.Construction.Passes.Tdn.RouteJ.inLabR en)))) :
    u = Tile.Construction.Frames.Frozen.tile f (Tile.Construction.Passes.Tdn.RouteOrient.rTile j p
        en) := by sorry

end RouteReceiving

end Tdn

end Passes

end Construction

end Tile
