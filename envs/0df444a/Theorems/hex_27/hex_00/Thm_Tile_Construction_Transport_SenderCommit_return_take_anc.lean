-- Prove2me | Theorems.hex_27.hex_00.Thm_Tile_Construction_Transport_SenderCommit_return_take_anc
-- name    : Tile.Construction.Transport.SenderCommit.return_take_anc
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T16:02:37.0421+00:00
-- url     : https://prove2.me/theorems/27005cac-2f36-5f23-99b1-1be3930b7f20
-- title:
--   Lemma return_take_anc (Transport.SenderCommit)
-- statement:
--   Auxiliary lemma `Tile.Construction.Transport.SenderCommit.return_take_anc` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Transport.SenderCommit`). Source docstring: **`Tile.Construction.Return.Take.return_take` with the ancestor relation and the whole word**: a registered SELECT return with an encoded even word has an actual semantic TAKE station of the same word among its raw ancestors. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Transport/SenderCommit.lean#L367

import Definitions.hex_f6.hex_87.Def_Tile_Construction_Invariant_FirstDecodeReduced_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Transport.SenderCommit

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Encoding.SideEncoder (bindingSet)

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent Tile.Construction.Invariant.SourceAncestry

open Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Select.PrefixEffect (EffectPath OutputPath namedTakeB)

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
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

theorem return_take_anc (ancestry : AuthenticatedAncestry raw)
    (child : history.NonseedOccurrence) (role : SelectReturnRole)
    (choice : Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
    (hsrc : (ancestry.registration child).source = .selectReturn role choice)
    (hodd : role.odd = false) (W p : Nat) (s : Fin 4)
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode W role.word.bits p s) :
    ∃ (a : history.NonseedOccurrence) (sr : SelectStationRole)
      (c : Option Tile.Construction.Passes.Out.OutgoingSource.EntryRef),
      Anc raw a child ∧ (ancestry.registration a).source = .selectStation sr c ∧ sr.IsTake ∧
        sr.word = role.word ∧ sr.odd = false ∧
        role.exit.output[sr.column.val]? = some true := by sorry

end

end SenderCommit

end Transport

end Construction

end Tile
