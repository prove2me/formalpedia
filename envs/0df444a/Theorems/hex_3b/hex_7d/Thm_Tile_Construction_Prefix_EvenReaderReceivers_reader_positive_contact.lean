-- Prove2me | Theorems.hex_3b.hex_7d.Thm_Tile_Construction_Prefix_EvenReaderReceivers_reader_positive_contact
-- name    : Tile.Construction.Prefix.EvenReaderReceivers.reader_positive_contact
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T05:13:22.40027+00:00
-- url     : https://prove2.me/theorems/3b7d738a-f403-520d-b3d5-59424d6f006e
-- title:
--   Lemma reader_positive_contact (Prefix.EvenReaderReceivers)
-- statement:
--   Auxiliary lemma `Tile.Construction.Prefix.EvenReaderReceivers.reader_positive_contact` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Prefix.EvenReaderReceivers`). Source docstring: STORE-shaped input-or-exact-child contract with the actual output bit recorded explicitly. A different bit is possible only at original EN index 4. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Prefix/EvenReaderReceivers.lean#L211

import Definitions.hex_12.hex_ea.Def_Tile_Construction_Prefix_EvenRoute
import Definitions.hex_84.hex_9e.Def_Tile_Construction_Prefix_EvenStationHeads
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Prefix.EvenReaderReceivers

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Prefix.State Tile.Construction.Prefix.Transition

open Tile.Construction.Prefix.PrefixStructuralReader

open Tile.Construction.Prefix.EvenStation (reader spellTile evenSpell)

open Tile.Construction.Prefix.ReaderSchedule (Edge sourceRole targetRole ordinal out)

open Tile.Construction.Prefix.EvenRoute

open Tile.Construction.Prefix.EvenReaderGeometry

open Tile.Construction.Prefix.EvenStoreStart (saKey startPort)

open Tile.Construction.Prefix.Spelling (northPortSpell)

open Tile.Construction.Family.OwnedFrame (turnJ)

open Tile.Construction.Family.ProbeTailOwnStrings (HeadIn Sep)

open Tile.Construction.Prefix.EvenStationHeads (EvenNs doneE)

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Family.Family.stock
  Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

theorem reader_positive_contact
    (turn : Fin 4) (s : State) (b : Bool) (i : Nat)
    (hi : i < (seg s b .reader).length)
    (u : PhysicalTile 3 String) (e : Direction 3)
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hp : 0 < bondStrength Tile.Construction.Platform.TileNumbering.glue.interactionLaw
      (Tile.Construction.Frames.Frozen.tile turn (cell s b (segStart s b .reader + i)).2) u e) :
    e = turnJ turn (inDir s b (segStart s b .reader + i)) ∨
    ∃ outputBit : Bool, (outputBit = b ∨ i = 4) ∧
      u = Tile.Construction.Frames.Frozen.tile turn
        (cell s outputBit (segStart s outputBit .reader + i + 1)).2 ∧
      e.opposite = turnJ turn
        (inDir s outputBit (segStart s outputBit .reader + i + 1)) := by sorry

end EvenReaderReceivers

end Prefix

end Construction

end Tile
