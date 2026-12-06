-- Prove2me | Theorems.hex_13.hex_2d.Thm_Tile_Construction_Tower_Outputs_return_take_prior
-- name    : Tile.Construction.Tower.Outputs.return_take_prior
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-25T14:56:41.754823+00:00
-- url     : https://prove2.me/theorems/132d272b-7691-55f9-bfda-1021eaa6b0b6
-- title:
--   Lemma return_take_prior (Tower.Outputs)
-- statement:
--   Auxiliary lemma `Tile.Construction.Tower.Outputs.return_take_prior` of the formal proof of Theorem 1.3 of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679) (module `Tile.Construction.Tower.Outputs`). Source docstring: **The TAKE of a registered SELECT return, as the prior root binding needs it** (`Tile.Construction.Transport.SenderCommit.return_take_anc` with the choice, written prefix, side and frame): a strictly earlier registered semantic TAKE station with its own birth as the retained choice, the return's word, its written prefix plus written bit a prefix of the exit output, and the return's side, parity and frame. The formal statement is the source declaration verbatim. It is a node only to keep each proof submission within the platform time limit.
-- source:
--   P.-E. Meunier, M. J. Patitz, S. M. Summers, G. Theyssier, A. Winslow, D. Woods, Intrinsic universality in tile self-assembly requires cooperation, SODA 2014, DOI 10.1137/1.9781611973402.56; long edition arXiv:1304.1679v2 (https://arxiv.org/abs/1304.1679v2), proof of Theorem 1.3 (TXT 177-178, p. 4; SODA p. 754) and its proof in Section 4 (TXT 1051-1942, pp. 22-40). Lean: https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Tower/Outputs.lean#L179

import Definitions.hex_f6.hex_87.Def_Tile_Construction_Invariant_FirstDecodeReduced_grp
set_option autoImplicit false
set_option relaxedAutoImplicit false

set_option autoImplicit false

namespace Tile.Construction.Tower.Outputs

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent Tile.Construction.Invariant.SourceAncestry

open Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Select.PrefixEffect (EffectPath OutputPath namedTakeB)

open Classical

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

section Complete

variable {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history}

theorem return_take_prior (ancestry : AuthenticatedAncestry raw)
    (child : history.NonseedOccurrence) (role : SelectReturnRole)
    (choice : Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
    (hsrc : (ancestry.registration child).source = .selectReturn role choice)
    (hodd : role.odd = false) (W p : Nat) (s : Fin 4)
    (hEnc : Tile.Construction.Select.Payload.Encodes code hcode W role.word.bits p s) :
    ∃ (a : history.NonseedOccurrence) (sr : SelectStationRole),
      Anc raw a child ∧ history.rank a < history.rank child ∧
      (ancestry.registration a).source = .selectStation sr (some (.birth (history.rank a))) ∧
      sr.IsTake ∧ sr.word = role.word ∧
      sr.trace.writtenPrefix ++ [sr.trace.row.bp] <+: role.exit.output ∧
      sr.side = role.side ∧ sr.odd = role.odd ∧ sr.frame = role.frame := by sorry

end Complete

end

end Outputs

end Tower

end Construction

end Tile
