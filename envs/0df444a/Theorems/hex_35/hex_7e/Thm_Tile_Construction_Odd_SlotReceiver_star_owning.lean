-- Prove2me | Theorems.hex_35.hex_7e.Thm_Tile_Construction_Odd_SlotReceiver_star_owning
-- name    : Tile.Construction.Odd.SlotReceiver.star_owning
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:48:31.927815+00:00
-- url     : https://prove2.me/theorems/357e8404-cebc-5940-bacb-ccc48f0408b4
-- title:
--   Lemma star_owning (Odd.SlotReceiver)
-- statement:
--   Auxiliary lemma `Tile.Construction.Odd.SlotReceiver.star_owning` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Odd.SlotReceiver`). Source docstring: Whole installed stock ownership for every original permitted odd slot query. The candidate tile is retained unchanged through all inventories. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Odd/SlotReceiver.lean#L1728

import Definitions.hex_82.hex_65.Def_Tile_Construction_Labels_SelExhaustion
import Definitions.hex_6f.hex_94.Def_Tile_Construction_Passes_Delay_DepositRepairStock
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Odd.SlotReceiver

open Tile.ATAM Tile.Geometry Tile.Checker

open Tile.Construction.Family.SelectSpelling

open Tile.Construction.Select.StoreSpelling

open Tile.Construction.Select.Select

attribute [local irreducible] Data.stock Data.rows Tile.Construction.Family.Inventory.stock
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

namespace Grammar

open Tile.Checker.CBPDescriptor

end Grammar

namespace Grammar

open Tile.Construction.Select.SpellInj

open Tile.Construction.Select.StoreSpelling

end Grammar

section NativeForm

open Tile.Construction.Select.SpellInj Tile.Construction.Labels.StringReplaceCertificate

end NativeForm

namespace Grammar

open Tile.Checker.CBPDescriptor Tile.Construction.Select.StoreSpelling

end Grammar

namespace Grammar

open Tile.Construction.Select.SpellInj

end Grammar

theorem star_owning (side : Fin 4) (r : Row)
    (hr : r ∈ (Tile.Construction.Family.Select.oddData side).elbow.rows) (j : Nat) (x : Slot)
    (hx : ((Tile.Construction.Family.Select.oddData side).elbow.slots r.b r.bp)[j]? = some x)
    (d : Direction 3) (l : Label)
    (hf : (Tile.Construction.Family.Select.oddData side).elbow.tile x.2.1 r d = some l)
    (hnot : ¬(j = 0 ∧ d = zm)) (u : TileType 3 (GluePort String))
    (hu : u ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock)
    (hface : u (Tile.Construction.Labels.SelExhaustion.σk side d).opposite =
      some (Tile.Construction.Frames.Frozen.label (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex
          side) (spell side (true,l)))) :
    u ∈ (Tile.Construction.Family.Select.physicalFamily side).stock := by sorry

end SlotReceiver

end Odd

end Construction

end Tile
