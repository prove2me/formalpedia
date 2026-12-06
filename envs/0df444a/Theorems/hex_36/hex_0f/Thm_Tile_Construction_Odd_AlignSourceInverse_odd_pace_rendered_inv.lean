-- Prove2me | Theorems.hex_36.hex_0f.Thm_Tile_Construction_Odd_AlignSourceInverse_odd_pace_rendered_inv
-- name    : Tile.Construction.Odd.AlignSourceInverse.odd_pace_rendered_inv
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:18:16.93453+00:00
-- url     : https://prove2.me/theorems/360f5177-c238-5789-b1ff-498c28ddf7b2
-- title:
--   Lemma odd_pace_rendered_inv (Odd.AlignHeaderAndEntry)
-- statement:
--   Auxiliary lemma `Tile.Construction.Odd.AlignSourceInverse.odd_pace_rendered_inv` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Odd.AlignHeaderAndEntry`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Odd/AlignHeaderAndEntry.lean#L1320

import Definitions.hex_ad.hex_0f.Def_Tile_Construction_Native_DispData_grp
import Definitions.hex_46.hex_78.Def_Tile_Construction_Select_BF0eOut_grp
import Definitions.hex_90.hex_7e.Def_Tile_Construction_Transport_TrunkTraces_part2
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Passes.Out.EvenAlignExclusion

open Tile.ATAM Tile.Geometry Tile.Checker

open Tile.Checker.CBPDescriptor

open Tile.Construction.Select.Select

open Tile.Construction.Family.SelectSpelling Tile.Construction.Select.StoreSpelling

end Tile.Construction.Passes.Out.EvenAlignExclusion

set_option autoImplicit false

namespace Tile.Construction.Odd.AlignSourceInverse

open Tile.ATAM Tile.Geometry

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.StoreSpelling

open Tile.Construction.Select.Select

end Tile.Construction.Odd.AlignSourceInverse

set_option autoImplicit false

namespace Tile.Construction.Odd.AlignInventory

open Tile.ATAM Tile.Geometry

open Tile.Construction.Family.SelectKeyedRoute

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Odd.AlignInventory

namespace Tile.Construction.Odd.AlignInventory

open Tile.ATAM Tile.Geometry

open Tile.Construction.Family.SelectKeyedRoute

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

end Tile.Construction.Odd.AlignInventory

set_option autoImplicit false

namespace Tile.Construction.Odd.InitialDispatchReification

open Tile.ATAM Tile.Geometry

open Tile.Checker.TreeStock (pos)

open Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.OutgoingSource (EntryRef cbpData cbpStationOrigin CbpColumn)

open Tile.Construction.Passes.Out.OutgoingSource.Dispatch (Root SourcePiece Occurrence)

open Tile.Construction.Transport.TrunkTraces (phaseWord_pos phaseTrace scanColumn)

open Tile.Construction.Select.SeamReification (cbpHeader)

end Tile.Construction.Odd.InitialDispatchReification

namespace Tile.Construction.Passes.Out.EvenAlignExclusion

open Tile.ATAM Tile.Geometry Tile.Checker

open Tile.Construction.Select.Select

open Tile.Construction.Family.SelectSpelling Tile.Construction.Select.StoreSpelling

end Tile.Construction.Passes.Out.EvenAlignExclusion

set_option autoImplicit false

namespace Tile.Construction.Odd.AlignSourceInverse

open Tile.ATAM Tile.Geometry

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.StoreSpelling

open Tile.Construction.Select.Select

theorem odd_pace_rendered_inv (side : Fin 4) (t : PTile)
    (ht : t ∈ (Tile.Construction.Family.Select.oddData side).elbow.stock)
    (hf : Tile.Construction.Native.SelectClassifier.renderSelect side true t zm =
      some (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          side)
        (Tile.Construction.Family.SelectKeyedRoute.launchSpell side false .pace))) :
    Tile.Construction.Native.SelectClassifier.renderSelect side true t =
      Tile.Construction.Select.SeamReification.cbpHeader side true 2 := by sorry

end AlignSourceInverse

end Odd

end Construction

end Tile
