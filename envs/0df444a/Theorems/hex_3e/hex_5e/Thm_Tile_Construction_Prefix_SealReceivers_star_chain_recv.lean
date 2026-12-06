-- Prove2me | Theorems.hex_3e.hex_5e.Thm_Tile_Construction_Prefix_SealReceivers_star_chain_recv
-- name    : Tile.Construction.Prefix.SealReceivers.star_chain_recv
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T18:30:33.175581+00:00
-- url     : https://prove2.me/theorems/3e5ee46b-44ae-56dc-a9f0-179db0688230
-- title:
--   Lemma star_chain_recv (Prefix.SealReceivers)
-- statement:
--   Auxiliary lemma `Tile.Construction.Prefix.SealReceivers.star_chain_recv` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Prefix.SealReceivers`). Source docstring: **Every U* receiver of a framed CHAIN wire is a framed CHAIN role** carrying the wire on the unframed receiving face. `y` is any installed producer of the framed wire (it fixes the old-label side of the new-tile trichotomy). The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/SealReceivers.lean#L160

import Definitions.hex_c9.hex_01.Def_Tile_Construction_Family_ProbeTailChainPrivateClass
import Definitions.hex_34.hex_de.Def_Tile_Construction_Prefix_PrefixeTypedOwned_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Tile.Construction.Prefix.SealReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Labels.SourceLabelGrammar (Closed)

open Tile.Construction.Family.ProbeTailChainPrivateClass (ChainCls chainHeads)

open Tile.Construction.Odd.StationPrivateExclusion (QueryHead)

open Tile.Construction.Prefix.ProbeTailRouteChainWire (W spellW launchS)

open Tile.Construction.Prefix.ProbeTailRouteChainTyped (ioT spellTile TW inF inW outs sealInF sealInW sealOuts sOutW sInW)

open Tile.Construction.Prefix.ProbeTailRouteChainReceiver (Node recv nodeTile nodeInF nodeInW)

open Tile.Construction.Prefix.SealLN (Role Phase)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  starInventory E N Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
  Tile.Construction.Passes.Delay.DepositRepairLabels.M
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem star_chain_recv (turn : Fin 4) (w : W) (hw : ChainCls (spellW w))
    (hH : Tile.Construction.Passes.Delay.DepositPrefixForeign.Head (spellW w))
        (y : PhysicalTile 3 String)
    (hy : y ∈ Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam.stock) (dy : Direction 3)
    (hyl : y dy = some (Tile.Construction.Frames.Frozen.label turn (spellW w)))
    (D : Direction 3) (x : PhysicalTile 3 String) (hx : x ∈ starInventory.stock)
    (hf : x D = some (Tile.Construction.Frames.Frozen.label turn (spellW w))) :
    ∃ r : CRole, x = Tile.Construction.Frames.Frozen.tile turn
        (Tile.Construction.Passes.Lift.ChainStock.faces r) ∧
      Tile.Construction.Passes.Lift.ChainStock.faces r ((turnJ turn).symm D) = some (spellW w) := by sorry

end SealReceivers

end Prefix

end Construction

end Tile
