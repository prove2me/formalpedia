-- Prove2me | Theorems.hex_46.hex_6a.Thm_Tile_Construction_Prefix_EvenTailReceivers_Fork_stitch_reset_receiver
-- name    : Tile.Construction.Prefix.EvenTailReceivers.Fork.stitch_reset_receiver
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:26:35.627437+00:00
-- url     : https://prove2.me/theorems/466a0192-0d89-5c8b-b0e6-499161048424
-- title:
--   Lemma stitch_reset_receiver (Prefix.EvenTailReceivers)
-- statement:
--   Auxiliary lemma `Tile.Construction.Prefix.EvenTailReceivers.Fork.stitch_reset_receiver` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Prefix.EvenTailReceivers`). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/EvenTailReceivers.lean#L2254

import Definitions.hex_84.hex_9e.Def_Tile_Construction_Prefix_EvenStationHeads
import Definitions.hex_34.hex_de.Def_Tile_Construction_Prefix_PrefixeTypedOwned_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Detour

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.Spelling (labelSpell)

open Tile.Construction.Prefix.EvenStoreStart (evenEdgeChars)

end Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Detour

namespace Tile.Construction.Prefix.EvenTailReceivers.NativeGeometry.Detour

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.NativeReturn (Pt toward)

open Tile.Construction.Prefix.Guide (axisSegment polyline guideTile thisPoint)

open Tile.Construction.Prefix.PathGeometry Tile.Construction.Prefix.PolylineAdjacency

attribute [local irreducible] Tile.Construction.Prefix.EvenStation.detour

end Tile.Construction.Prefix.EvenTailReceivers.NativeGeometry.Detour

namespace Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Detour

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation

open Tile.Construction.Prefix.EvenRoute

open NativeGeometry.Detour

attribute [local irreducible] Tile.Construction.Prefix.EvenStation.detour

end Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Detour

namespace Tile.Construction.Prefix.EvenTailReceivers.NativeGeometry.Guide

attribute [local irreducible] Tile.Construction.Prefix.EvenStation.detour

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Guide Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.NativeReturn (toward)

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

end Tile.Construction.Prefix.EvenTailReceivers.NativeGeometry.Guide

namespace Tile.Construction.Prefix.EvenTailReceivers.NativeGeometry.Guide

attribute [local irreducible] Tile.Construction.Prefix.EvenStation.detour

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Tail

open Tile.Construction.Prefix.EvenRoute

attribute [local irreducible]
  Tile.Construction.Prefix.EvenRoute.cell Tile.Construction.Prefix.EvenRoute.segStart
  Tile.Construction.Prefix.EvenRoute.outDir
  Tile.Construction.Prefix.EvenTailReceivers.NativeGeometry.Guide.position

attribute [local irreducible] Tile.Construction.Prefix.EvenRoute.inDir
  Tile.Construction.Prefix.EvenTailReceivers.NativeGeometry.Guide.move

end Tile.Construction.Prefix.EvenTailReceivers.NativeGeometry.Guide

namespace Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Guide

attribute [local irreducible] Tile.Construction.Prefix.EvenStation.detour

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.Guide

open Tile.Construction.Prefix.EvenStation (reader native spellTile evenSpell family)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenTailReceivers.NativeGeometry.Guide

end Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Guide

namespace Tile.Construction.Prefix.EvenTailReceivers.Guide

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Guide

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenTailReceivers.NativeGeometry.Guide

open Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Guide

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Family.ProbeTailOwnStrings (HeadIn Sep)

open Tile.Construction.Prefix.EvenStationHeads (EvenNs doneE)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

end Tile.Construction.Prefix.EvenTailReceivers.Guide

namespace Tile.Construction.Prefix.EvenTailReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation (spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Family.OwnedFrame (turnJ)

open NativeGeometry.Guide

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

end Tile.Construction.Prefix.EvenTailReceivers

namespace Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Detour

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation Tile.Construction.Prefix.EvenRoute

open NativeGeometry.Detour

attribute [local irreducible] Tile.Construction.Prefix.EvenStation.detour

end Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Detour

namespace Tile.Construction.Prefix.EvenTailReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation Tile.Construction.Prefix.EvenRoute

open NativeGeometry.Detour

attribute [local irreducible] Tile.Construction.Prefix.EvenStation.detour

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Family.ProbeTailOwnStrings (HeadIn)

open Tile.Construction.Prefix.EvenStationHeads (EvenNs doneE)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

end Tile.Construction.Prefix.EvenTailReceivers

namespace Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Fork

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader Tile.Construction.Prefix.Store

open Tile.Construction.Prefix.NativeReturn Tile.Construction.Prefix.StationShift

open Tile.Construction.Prefix.Station

open Tile.Construction.Prefix.Guide Tile.Construction.Prefix.Tail

open Tile.Construction.Prefix.EvenStation (reader spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Family.ProbeTailOwnStrings (HeadIn Sep)

end Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Fork

namespace Tile.Construction.Prefix.EvenTailReceivers.Fork

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.Station (forkTile resetKey)

open Tile.Construction.Prefix.EvenStation (reader spellTile evenSpell)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.Spelling

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Family.ProbeTailOwnStrings (HeadIn Sep)

open Tile.Construction.Prefix.EvenStationHeads (EvenNs doneE)

open Tile.Construction.Prefix.EvenTailReceivers.NativeFibre.Fork

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem stitch_reset_receiver (t : PhysicalTile 3 String)
    (ht : t ∈ Tile.Construction.Prefix.Stitch.family.stock)
    (hf : t ym = some Tile.Construction.Prefix.Stitch.resetEntry) :
    t = Tile.Construction.Prefix.Stitch.faces firstReset := by sorry

end Fork

end EvenTailReceivers

end Prefix

end Construction

end Tile
