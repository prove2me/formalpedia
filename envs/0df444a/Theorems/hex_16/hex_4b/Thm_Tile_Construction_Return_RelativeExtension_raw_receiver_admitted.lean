-- Prove2me | Theorems.hex_16.hex_4b.Thm_Tile_Construction_Return_RelativeExtension_raw_receiver_admitted
-- name    : Tile.Construction.Return.RelativeExtension.raw_receiver_admitted
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:13:42.940822+00:00
-- url     : https://prove2.me/theorems/164b5b5f-6acf-575c-8b72-44a0122ba139
-- title:
--   Lemma raw_receiver_admitted (Return.RelativeExtension)
-- statement:
--   Auxiliary lemma `Tile.Construction.Return.RelativeExtension.raw_receiver_admitted` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Return.RelativeExtension`). Source docstring: Every original receiver-parent role admits the actual next birth. The actual bounded source index selects all internal and terminal cases; no future registration or completed-receiver hypothesis is assumed. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Return/RelativeExtension.lean#L49

import Definitions.hex_15.hex_6b.Def_Tile_Construction_Select_SeamLifts
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Return.RelativeExtension

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Tower.FrozenBirthContract

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

theorem raw_receiver_admitted
    {finish : (simulator code hcode hseed).State}
    {history : SourceHistory code hcode hseed finish}
    (raw : RawSkeleton history) {n : Nat} (T : Tile.Construction.Tower.BirthChain.Tower raw n)
    (child : history.NonseedOccurrence) (atRank : history.rank child = n)
    (parent : history.NonseedOccurrence)
    (earlier : history.rank parent < history.rank child)
    (parentRef : (raw.parent child).atom.ref = .birth (history.rank parent))
    (context : ReceiverContext code) (role : ReceiverRole hcode hseed context)
    (source : (Tile.Construction.Tower.BirthStep.prevOf T child atRank parent earlier).source =
      .receiver context role) :
    Tile.Construction.Select.SeamLifts.Admitted raw child
        (Tile.Construction.Tower.BirthStep.prevOf T child atRank) := by sorry

end

end RelativeExtension

end Return

end Construction

end Tile
