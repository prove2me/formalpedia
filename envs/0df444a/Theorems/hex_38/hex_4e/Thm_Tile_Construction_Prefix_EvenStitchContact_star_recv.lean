-- Prove2me | Theorems.hex_38.hex_4e.Thm_Tile_Construction_Prefix_EvenStitchContact_star_recv
-- name    : Tile.Construction.Prefix.EvenStitchContact.star_recv
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T18:08:42.071636+00:00
-- url     : https://prove2.me/theorems/384e2b7f-b90b-5761-9079-546dded503e6
-- title:
--   Lemma star_recv (Prefix.EvenStitchContact)
-- statement:
--   Auxiliary lemma `Tile.Construction.Prefix.EvenStitchContact.star_recv` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Prefix.EvenStitchContact`). Source docstring: Every U* receiver of a framed even stitch label produced by a stitch role is a framed source tile of the stitch or of the retained even seal, on the unframed receiving face. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/EvenStitchContact.lean#L195

import Definitions.hex_20.hex_7f.Def_Tile_Construction_Prefix_EvenPlatform
import Definitions.hex_34.hex_de.Def_Tile_Construction_Prefix_PrefixeTypedOwned_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

set_option linter.constructorNameAsVariable false

namespace Tile.Construction.Prefix.EvenStitchContact

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Passes.Delay.DepositRepairStock

open Tile.Construction.Labels.SourceLabelGrammar (Closed)

open Tile.Construction.Family.OwnedCore

open Tile.Construction.Family.OwnedFamHeads

open Tile.Construction.Prefix.ProbeTailRouteChainWire (W Tag tag Incomparable)

open Tile.Construction.Prefix.ProbeTailRouteChainTyped (TW inF inW outs)

open Tile.Construction.Prefix.ProbeTailRouteChainReceiver (nodeInF)

open Tile.Construction.Prefix.EvenWire (spellE spellTileE toChain cap14 preE restE)

open Tile.Construction.Prefix.EvenPlatform (EvenCls evenHeads)

open Tile.Construction.Prefix.EvenStitchRoles (frameRole evenCapTile)

open Tile.Construction.Prefix.Return (xp zp zm)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  starInventory E N Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
  Tile.Construction.Passes.Delay.DepositRepairLabels.M
      Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

theorem star_recv
    (turn : Fin 4) (r : Role) (d : Direction 3) (l : String)
    (hl : Tile.Construction.Prefix.Stitch.faces r d = some l) (hE : EvenCls l)
    (x : PhysicalTile 3 String) (hx : x ∈ starInventory.stock)
    (hf : x (turnJ turn d).opposite = some (Tile.Construction.Frames.Frozen.label turn l)) :
    (∃ u ∈ Tile.Construction.Prefix.Stitch.family.fibre d.opposite (some l), x =
        Tile.Construction.Frames.Frozen.tile turn u) ∨
    (∃ u ∈ Tile.Construction.Prefix.Lo3PrefixEven.sealFamily.fibre d.opposite (some l),
      x = Tile.Construction.Frames.Frozen.tile turn u) := by sorry

end EvenStitchContact

end Prefix

end Construction

end Tile
